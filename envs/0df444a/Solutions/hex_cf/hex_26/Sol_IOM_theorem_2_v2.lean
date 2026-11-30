-- Prove2me | solution 1 for IOM.theorem_2_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-28T00:27:29.681712+00:00
-- url     : https://prove2.me/submissions/64380477-33c2-44a4-a3e0-84a137fbda0c

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Theorems.hex_8e.hex_33.Thm_IOM_switching_lemma
import Theorems.hex_a6.hex_03.Thm_IOM_caseA_prob_le
import Theorems.hex_a2.hex_c2.Thm_IOM_caseB_prob_le
import Theorems.hex_d7.hex_5b.Thm_IOM_caseB_count_eq_and_le
import Theorems.hex_9d.hex_68.Thm_IOM_gcmPoly_irreducible
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Finite.List

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
/-! # Theorem 2 corrected (IOM 2012, p. 12, (14) plus Case (C)'s term) — Blueprint

Route (Appendix E with the game switch done by a no-repeat argument):
* `simAdv` (B) simulates the authenticity experiment of `A` with a block-function oracle E: it queries
  `E 0 = L`, then all counter blocks `I[0..m]` of each encryption query, and `E(I'[0])` for a decryption
  query; it outputs `true` as soon as a decryption query is valid; it aborts (`ret false`) when the
  guard `Good` (the resources) would fail.
* PartS: Perm world, `advAuth ≤ Pr[B ⇒ 1]`; B makes ≤ 1 + σ + q + q' queries.  switching_lemma.
* PartD: random-function world, pointwise in F: B ⇒ 1 only if an encryption-counter collision happens
  (`badAdv` ⇒ 1) or some k-th decryption query is accepted (`testAdv k` ⇒ 1).
* PartN: `badAdv` and `testAdv k` never repeat a query, so a random function answers them with
  independent uniform blocks.
* PartF: in that fresh world the replies are independent of L, and the collision / acceptance events are
  counted over L: Cases (A),(B) for `badAdv` ((29),(30)); Cases (C),(D) and the tag for `testAdv k`.
-/
/-! ## Definitions -/
/-- History of an authenticity run. -/
abbrev Hist := List (AuthQuery × AuthReply)

/-- Resources, domain and no trivial queries, on a history. -/
def Good (τ q q' σ ℓN ℓA : ℕ) (h : Hist) : Prop :=
  AuthTranscriptOk τ q q' σ ℓN ℓA h

/-- The guard of the simulation: the history extended by the new query (reply placeholder `⊥`). -/
def Guard (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (x : AuthQuery) : Prop :=
  Good τ q q' σ ℓN ℓA (h ++ [(x, .inr none)])

/-- Query the blocks in order, then continue with the list of replies. -/
def queryList : List Block → (List Block → OracleAdv Block Block) → OracleAdv Block Block
  | [], k => k []
  | x :: xs, k => .query x fun y => queryList xs fun ys => k (y :: ys)

/-- The counter blocks `I[0], I[1], …, I[m]` of nonce `N` under key `L` (Fig. 1). -/
noncomputable def pts (L : Block) (N : Bits) (m : ℕ) : List Block :=
  (List.range (m + 1)).map fun j => inc^[j] (initCounter L N)

/-- The reply of `GCM-ℰ` computed from `L = E 0`, `E I[0]` and `(E I[1], …, E I[m])`. -/
noncomputable def encReply (τ : ℕ) (L e0 : Block) (stream : List Block) (A M : Bits) : Bits × Bits :=
  let C := xorBits M (msb M.length ((stream.map Block.toBits).flatten))
  (C, msb τ (e0 ^^^ ghash L A C).toBits)

/-- GCM's decryption domain (p. 3). -/
def decDom (N A C : Bits) : Prop :=
  1 ≤ N.length ∧ N.length ≤ 2 ^ 64 - 1 ∧ A.length ≤ 2 ^ 64 - 1 ∧ C.length ≤ 128 * (2 ^ 32 - 2)

/-- Whether `GCM-𝒟` accepts `(N, A, C, T)` (tag check and domain), given `L = E 0`, `e0 = E I[0]`. -/
noncomputable def decValid (τ : ℕ) (L e0 : Block) (N A C T : Bits) : Bool :=
  decide (decDom N A C ∧ T = msb τ (e0 ^^^ ghash L A C).toBits)

/-- The simulation of `A` given `L = E 0` and the history so far. -/
noncomputable def sim (τ q q' σ ℓN ℓA : ℕ) (L : Block) : AuthAdv → Hist → OracleAdv Block Block
  | .ret _, _ => .ret false
  | .sample p k, h => .sample p fun i => sim τ q q' σ ℓN ℓA L (k i) h
  | .query x k, h =>
    if Guard τ q q' σ ℓN ℓA h x then
      match x with
      | .inl (N, A, M) =>
        queryList (pts L N (blockLen 128 M)) fun vs =>
          sim τ q q' σ ℓN ℓA L (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
            (h ++ [(x, .inl (encReply τ L (vs.headD 0) vs.tail A M))])
      | .inr (N, A, C, T) =>
        .query (initCounter L N) fun e0 =>
          if decValid τ L e0 N A C T then .ret true
          else sim τ q q' σ ℓN ℓA L (k (.inr none)) (h ++ [(x, .inr none)])
    else .ret false

/-- The block-function adversary B. -/
noncomputable def simAdv (τ q q' σ ℓN ℓA : ℕ) (A : AuthAdv) : OracleAdv Block Block :=
  .query 0 fun L => sim τ q q' σ ℓN ℓA L A []

/-- The encryption records `(N, A, M, C, T)` of a history. -/
def encRecs : Hist → List (Bits × Bits × Bits × Bits × Bits)
  | [] => []
  | (.inl (N, A, M), .inl (C, T)) :: t => (N, A, M, C, T) :: encRecs t
  | _ :: t => encRecs t

/-- The blocks queried so far by `badAdv` / `testAdv`: `0` and every counter block of every encryption
record of the history. -/
noncomputable def usedPts (L : Block) (h : Hist) : List Block :=
  0 :: (encRecs h).flatMap fun e => pts L e.1 (blockLen 128 e.2.2.1)

/-- A counter block of the encryption query `(N, ·, M)` was already used (Cases (A), (B)). -/
def encColl (L : Block) (h : Hist) (N M : Bits) : Prop :=
  ∃ p ∈ pts L N (blockLen 128 M), p ∈ usedPts L h

/-- The encryption record of the history with nonce `N`, if any (case Q1 of p. 25). -/
def encLookup (h : Hist) (N : Bits) : Option (Bits × Bits × Bits × Bits × Bits) :=
  (encRecs h).find? fun e => decide (e.1 = N)

/-- Validity of `(N, A, C, T)` computed from the encryption record `e = (N, A_j, M_j, C_j, T_j)` with the
same nonce: `T = T_j ⊕ msb_τ(GHASH_L(A_j, C_j) ⊕ GHASH_L(A, C))` (eq. (34)). -/
noncomputable def q1Valid (τ : ℕ) (L : Block) (N A C T : Bits) (e : Bits × Bits × Bits × Bits × Bits) : Bool :=
  decide (decDom N A C ∧
    T = xorBits e.2.2.2.2 (msb τ (ghash L e.2.1 e.2.2.2.1 ^^^ ghash L A C).toBits))

/-- `badAdv` given `L`: simulate `A` (decryption replies `⊥`, no decryption calls); output `true` at the
first encryption-counter collision. -/
noncomputable def simBad (τ q q' σ ℓN ℓA : ℕ) (L : Block) : AuthAdv → Hist → OracleAdv Block Block
  | .ret _, _ => .ret false
  | .sample p k, h => .sample p fun i => simBad τ q q' σ ℓN ℓA L (k i) h
  | .query x k, h =>
    if Guard τ q q' σ ℓN ℓA h x then
      match x with
      | .inl (N, A, M) =>
        if encColl L h N M then .ret true else
        queryList (pts L N (blockLen 128 M)) fun vs =>
          simBad τ q q' σ ℓN ℓA L (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
            (h ++ [(x, .inl (encReply τ L (vs.headD 0) vs.tail A M))])
      | .inr _ => simBad τ q q' σ ℓN ℓA L (k (.inr none)) (h ++ [(x, .inr none)])
    else .ret false

/-- The collision adversary. -/
noncomputable def badAdv (τ q q' σ ℓN ℓA : ℕ) (A : AuthAdv) : OracleAdv Block Block :=
  .query 0 fun L => simBad τ q q' σ ℓN ℓA L A []

/-- The test of the decryption query `(N, A, C, T)` by `testAdv`: invalid inputs fail; with a nonce of an
earlier encryption record, eq. (34); a counter `I'[0]` already used (Cases (C), (D)) counts as success;
otherwise query `E(I'[0])` and check the tag. -/
noncomputable def decTest (τ : ℕ) (L : Block) (h : Hist) (N A C T : Bits) : OracleAdv Block Block :=
  if decDom N A C then
    match encLookup h N with
    | some e => .ret (q1Valid τ L N A C T e)
    | none =>
      if initCounter L N ∈ usedPts L h then .ret true
      else .query (initCounter L N) fun e0 => .ret (decValid τ L e0 N A C T)
  else .ret false

/-- `testAdv k` given `L`: simulate `A` as `simBad` does, aborting (`false`) at a collision, and test only
the `k`-th decryption query (counted from 0). -/
noncomputable def simK (τ q q' σ ℓN ℓA : ℕ) (L : Block) : ℕ → AuthAdv → Hist → OracleAdv Block Block
  | _, .ret _, _ => .ret false
  | n, .sample p k, h => .sample p fun i => simK τ q q' σ ℓN ℓA L n (k i) h
  | n, .query x k, h =>
    if Guard τ q q' σ ℓN ℓA h x then
      match x with
      | .inl (N, A, M) =>
        if encColl L h N M then .ret false else
        queryList (pts L N (blockLen 128 M)) fun vs =>
          simK τ q q' σ ℓN ℓA L n (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
            (h ++ [(x, .inl (encReply τ L (vs.headD 0) vs.tail A M))])
      | .inr (N, A, C, T) =>
        match n with
        | 0 => decTest τ L h N A C T
        | n + 1 => simK τ q q' σ ℓN ℓA L n (k (.inr none)) (h ++ [(x, .inr none)])
    else .ret false

/-- The adversary testing the `k`-th decryption query. -/
noncomputable def testAdv (τ q q' σ ℓN ℓA : ℕ) (k : ℕ) (A : AuthAdv) : OracleAdv Block Block :=
  .query 0 fun L => simK τ q q' σ ℓN ℓA L k A []

/-- The fresh oracle: every query answered by an independent uniform block. -/
noncomputable def freshRun (B : OracleAdv Block Block) : PMF Bool := B.run fun _ => randBlock

/-- The random-function world. -/
noncomputable def rfRun (B : OracleAdv Block Block) : PMF Bool :=
  randFunc.bind fun F => B.run fun x => PMF.pure (F x)

/-- `B` never queries a block twice, on any path. -/
def NoRepeat (B : OracleAdv Block Block) : Prop :=
  B.AllPaths (fun _ _ => True) (fun h => (h.map Prod.fst).Nodup) []

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartU
open IOM IOM.T2V
variable {α : Type*}
open IOM
variable {α : Type*}
/-! ## chunks -/
/-- Specification of `toChunks`. -/
def ch (n : ℕ) (l : List α) : List (List α) :=
  if h : l = [] ∨ n = 0 then (if l = [] then [] else [l]) else l.take n :: ch n (l.drop n)
termination_by l.length
decreasing_by
  simp only [not_or] at h
  have : l ≠ [] := h.1
  have : 0 < l.length := List.length_pos_iff.mpr this
  simp; omega

theorem ch_eq (n : ℕ) (hn : 0 < n) (l : List α) (hl : l ≠ []) : ch n l = l.take n :: ch n (l.drop n) := by
  rw [ch]; simp [hl, hn.ne']

theorem ch_nil (n : ℕ) : ch n ([] : List α) = [] := by rw [ch]; simp

theorem go_eq (n : ℕ) (hn : 0 < n) (xs : List α) :
    ∀ (acc1 : Array α) (acc2 : Array (List α)), 0 < acc1.size → acc1.size ≤ n →
      List.toChunks.go n xs acc1 acc2 = acc2.toList ++ ch n (acc1.toList ++ xs) := by
  induction xs with
  | nil =>
    intro acc1 acc2 h1 h2
    simp only [List.toChunks.go, List.append_nil, Array.toList_push]
    have hne : acc1.toList ≠ [] := List.ne_nil_of_length_pos (by simpa using h1)
    rw [ch_eq n hn _ hne]
    have h3 : acc1.toList.length ≤ n := by simpa using h2
    rw [List.take_of_length_le h3, List.drop_of_length_le h3, ch_nil]
  | cons x xs ih =>
    intro acc1 acc2 h1 h2
    simp only [List.toChunks.go]
    by_cases hs : acc1.size = n
    · have hb : (acc1.size == n) = true := by simpa using hs
      simp only [hb, if_true]
      rw [ih _ _ (by simp) (by simp; omega)]
      have hne : acc1.toList ++ x :: xs ≠ [] := by simp
      rw [ch_eq n hn _ hne]
      have h3 : acc1.toList.length = n := by simpa using hs
      have e1 : (acc1.toList ++ x :: xs).take n = acc1.toList := by
        rw [List.take_append_of_le_length (by omega)]; exact List.take_of_length_le (le_of_eq h3)
      have h4 : (acc1.toList ++ x :: xs).drop n = x :: xs := by
        rw [List.drop_append_of_le_length (by omega)]; simp [h3]
      rw [e1, h4]; simp
    · have hb : (acc1.size == n) = false := by simpa using hs
      simp only [hb]
      have hsz : (acc1.push x).size ≤ n := by simp; omega
      rw [ih _ _ (by simp) hsz]
      simp

theorem toChunks_eq (n : ℕ) (hn : 0 < n) (l : List α) : l.toChunks n = ch n l := by
  cases l with
  | nil => simp [List.toChunks, ch_nil]
  | cons x xs =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show List.toChunks.go (n+1) xs #[x] #[] = _
    rw [go_eq (n+1) hn xs _ _ (by simp) (by simp)]
    simp

theorem ch_spec (n : ℕ) (hn : 0 < n) : ∀ (m : ℕ) (l : List α), l.length = n * m →
    (ch n l).length = m ∧ (∀ c ∈ ch n l, c.length = n) ∧ (ch n l).flatten = l := by
  intro m
  induction m with
  | zero => intro l hl; simp at hl; subst hl; simp [ch_nil]
  | succ m ih =>
    intro l hl
    have hne : l ≠ [] := by intro h; subst h; simp at hl; omega
    rw [ch_eq n hn l hne]
    have hd : (l.drop n).length = n * m := by simp [hl, Nat.mul_succ]
    obtain ⟨h1, h2, h3⟩ := ih _ hd
    have ht : (l.take n).length = n := by simp [hl, Nat.mul_succ]
    refine ⟨by simp [h1], ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ht
      · exact h2 c hc
    · simp [h3]

/-! ## int, str, blocks -/
theorem foldl_int (l : Bits) (acc : ℕ) :
    l.foldl (fun acc b => 2 * acc + b.toNat) acc = acc * 2 ^ l.length + int l := by
  induction l generalizing acc with
  | nil => simp [int]
  | cons b t ih =>
    have h1 : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
      unfold int
      simp only [List.foldl_cons]
      rw [ih, ih]; simp
    rw [List.foldl_cons, ih, h1]; simp only [List.length_cons, pow_succ]
    have : 2 * acc * 2 ^ t.length = acc * (2 ^ t.length * 2) := by ring
    ring

theorem int_cons (b : Bool) (t : Bits) : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
  unfold int
  simp only [List.foldl_cons]
  rw [foldl_int]; simp [int]

theorem int_lt (l : Bits) : int l < 2 ^ l.length := by
  induction l with
  | nil => simp [int]
  | cons b t ih =>
    rw [int_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem int_testBit (l : Bits) : ∀ i (hi : i < l.length),
    (int l).testBit (l.length - 1 - i) = l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons b t ih =>
    intro i hi
    have hlt := int_lt t
    rw [int_cons, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    simp only [List.length_cons]
    cases i with
    | zero =>
      have : ¬ (t.length + 1 - 1 - 0 < t.length) := by omega
      rw [if_neg this]
      have : t.length + 1 - 1 - 0 - t.length = 0 := by omega
      rw [this]; cases b <;> simp
    | succ k =>
      have h1 : t.length + 1 - 1 - (k + 1) < t.length := by simp at hi; omega
      rw [if_pos h1]
      have := ih k (by simp at hi; omega)
      have e : t.length + 1 - 1 - (k + 1) = t.length - 1 - k := by omega
      have e' : t.length - (k + 1) = t.length - 1 - k := by omega
      simpa [e, e'] using this

theorem int_inj (a b : Bits) (hl : a.length = b.length) (h : int a = int b) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have e1 := int_testBit a i h1
  have e2 := int_testBit b i h2
  rw [← e1, ← e2, h, hl]

theorem length_str (ℓ a : ℕ) : (str ℓ a).length = ℓ := by simp [str]

theorem getElem_str (ℓ a i : ℕ) (hi : i < (str ℓ a).length) :
    (str ℓ a)[i] = a.testBit (ℓ - 1 - i) := by
  simp [str]

theorem int_str (ℓ a : ℕ) : int (str ℓ a) = a % 2 ^ ℓ := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < ℓ
  · have h1 : ℓ - 1 - k < (str ℓ a).length := by rw [length_str]; omega
    have := int_testBit (str ℓ a) (ℓ - 1 - k) h1
    rw [length_str, getElem_str] at this
    have e : ℓ - 1 - (ℓ - 1 - k) = k := by omega
    rw [e] at this
    rw [this]; simp [hk]
  · have := int_lt (str ℓ a)
    rw [length_str] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hk]

theorem length_toBits (x : Block) : x.toBits.length = 128 := by unfold Block.toBits; exact List.length_ofFn

theorem getElem_toBits (x : Block) (i : ℕ) (hi : i < x.toBits.length) :
    x.toBits[i] = x.getMsbD i := by
  change (List.ofFn fun i : Fin 128 => x.getMsbD i)[i]'hi = _
  exact List.getElem_ofFn ..

theorem int_toBits (x : Block) : int x.toBits = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 128
  · have h1 : 127 - k < x.toBits.length := by rw [length_toBits]; omega
    have := int_testBit x.toBits (127 - k) h1
    rw [length_toBits, getElem_toBits, BitVec.getMsbD_eq_getLsbD] at this
    have e : 128 - 1 - (127 - k) = k := by omega
    rw [e] at this
    rw [this]
    have h128 : 127 - k < 128 := by omega
    simp [h128]
    rfl
  · have := int_lt x.toBits
    rw [length_toBits] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem ofBits_toBits (x : Block) : Block.ofBits x.toBits = x := by
  unfold Block.ofBits
  rw [int_toBits]; simp

theorem toBits_ofBits (X : Bits) (hX : X.length = 128) : (Block.ofBits X).toBits = X := by
  apply int_inj _ _ (by rw [length_toBits, hX])
  rw [int_toBits]
  unfold Block.ofBits
  simp only [BitVec.toNat_ofNat]
  have := int_lt X
  rw [hX] at this
  exact Nat.mod_eq_of_lt this

theorem length_xorBits (X Y : Bits) : (xorBits X Y).length = min X.length Y.length := by
  simp [xorBits]

theorem toBits_xor (x y : Block) : (x ^^^ y).toBits = xorBits x.toBits y.toBits := by
  apply List.ext_getElem
  · rw [length_toBits, length_xorBits, length_toBits, length_toBits]; simp
  · intro i h1 h2
    simp only [xorBits, List.getElem_zipWith, getElem_toBits, BitVec.getMsbD_xor]

/-! ## inc -/
theorem msb_len (X : Bits) (hX : X.length = 128) : (msb 96 X).length = 96 := by
  simp [msb, hX]

theorem lsb_len (X : Bits) (hX : X.length = 128) : (lsb 32 X).length = 32 := by
  simp [lsb, hX]

theorem msb_lsb (X : Bits) (hX : X.length = 128) : msb 96 X ++ lsb 32 X = X := by
  unfold msb lsb
  rw [hX]
  exact List.take_append_drop 96 X

theorem str_int (y : Bits) (hy : y.length = 32) : str 32 (int y) = y := by
  apply int_inj _ _ (by rw [length_str, hy])
  rw [int_str]
  have := int_lt y
  rw [hy] at this
  exact Nat.mod_eq_of_lt this

theorem msb_append (A B : Bits) (hA : A.length = 96) : msb 96 (A ++ B) = A := by
  simp [msb, hA]

theorem lsb_append (A B : Bits) (hB : B.length = 32) (hA : A.length = 96) : lsb 32 (A ++ B) = B := by
  unfold lsb
  simp [hA, hB]

theorem inc_iterate (X : Block) (k : ℕ) :
    inc^[k] X = Block.ofBits (msb 96 X.toBits ++
      str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)) := by
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.add_zero]
    have := int_lt (lsb 32 X.toBits)
    rw [lsb_len _ (length_toBits X)] at this
    rw [Nat.mod_eq_of_lt this, str_int _ (lsb_len _ (length_toBits X)), msb_lsb _ (length_toBits X),
      ofBits_toBits]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold inc
    have hl : (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
      simp [hA, length_str]
    rw [toBits_ofBits _ hl, msb_append _ _ hA, lsb_append _ _ (length_str _ _) hA, int_str]
    congr 3
    omega

/-! ## the collision set -/

end IOM.T2V.PartU
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartU
open IOM IOM.T2V
variable {α : Type*}
open IOM
variable {α : Type*}
open Polynomial
/-! ## polynomials -/
theorem coeff_toPoly (a : Block) (k : ℕ) :
    (toPoly a).coeff k = if k < 128 ∧ a.getMsbD k = true then 1 else 0 := by
  unfold toPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < 128
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · by_cases hb : a.getMsbD k = true <;> simp [hb, hk]
    · intro j _ hj
      have : k ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      by_cases hb : a.getMsbD j = true <;> simp [hb, Polynomial.coeff_X_pow, this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro j _
      have : k ≠ (j : ℕ) := by have := j.2; omega
      by_cases hb : a.getMsbD j = true <;> simp [hb, Polynomial.coeff_X_pow, this]

theorem toPoly_xor (a b : Block) : toPoly (a ^^^ b) = toPoly a + toPoly b := by
  ext k
  rw [Polynomial.coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, BitVec.getMsbD_xor]
  by_cases hk : k < 128
  · cases h1 : a.getMsbD k <;> cases h2 : b.getMsbD k <;> simp [hk] <;> decide
  · simp [hk]

theorem toPoly_zero : toPoly 0 = 0 := by
  ext k; rw [coeff_toPoly]; simp

theorem sum_testBit (c : ℕ → Bool) (n : ℕ) :
    ∀ j, (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0).testBit j =
      (decide (j < n) && c (n - 1 - j)) := by
  induction n with
  | zero => intro j; simp
  | succ n ih =>
    have hs : (∑ i ∈ Finset.range (n + 1), if c i = true then 2 ^ (n + 1 - 1 - i) else 0) =
        2 * (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0) +
          (if c n = true then 1 else 0) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have : ∀ i ∈ Finset.range n, (if c i = true then 2 ^ (n + 1 - 1 - i) else 0) =
          2 * (if c i = true then 2 ^ (n - 1 - i) else 0) := by
        intro i hi
        have hi := Finset.mem_range.mp hi
        have : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
        rw [this, pow_succ]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl this]
      simp
    rw [hs]
    intro j
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      cases hc : c n <;> simp [hc, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ]
      have : (2 * (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0) +
          (if c n = true then 1 else 0)) / 2 =
          ∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0 := by
        split_ifs <;> omega
      rw [this, ih j]
      have e : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
      rw [e]
      by_cases h : j < n <;> simp [h]

theorem getMsbD_ofPoly (f : (ZMod 2)[X]) (i : ℕ) (hi : i < 128) :
    (ofPoly f).getMsbD i = decide (f.coeff i = 1) := by
  unfold ofPoly
  rw [BitVec.getMsbD_eq_getLsbD]
  simp only [BitVec.getLsbD_ofNat]
  have h1 := sum_testBit (fun i => decide (f.coeff i = 1)) 128 (127 - i)
  rw [← Fin.sum_univ_eq_sum_range (fun i => if decide (f.coeff i = 1) = true then 2 ^ (128 - 1 - i) else 0)] at h1
  simp only [decide_eq_true_eq] at h1
  have e : 128 - 1 - (127 - i) = i := by omega
  have e2 : (fun i : Fin 128 => if f.coeff i = 1 then 2 ^ (128 - 1 - (i : ℕ)) else 0) =
      (fun i : Fin 128 => if f.coeff i = 1 then 2 ^ (127 - (i : ℕ)) else 0) := by
    funext i; rfl
  rw [e2] at h1
  have h127 : 127 - i < 128 := by omega
  simp [hi, h127] at h1 ⊢
  rw [h1]
  simp
  rw [show 127 - (127 - i) = i by omega]

theorem zmod2_eq (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

theorem toPoly_ofPoly (f : (ZMod 2)[X]) (hf : f.degree < 128) : toPoly (ofPoly f) = f := by
  ext k
  rw [coeff_toPoly]
  by_cases hk : k < 128
  · rw [getMsbD_ofPoly f k hk]
    rcases zmod2_eq (f.coeff k) with h | h <;> simp [h, hk]
  · have : f.coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_degree_lt
      refine lt_of_lt_of_le hf ?_
      exact_mod_cast (not_lt.mp hk)
    simp [hk, this]

/-! ## the field model -/
instance factIrr : Fact (Irreducible gcmPoly) := ⟨IOM.gcmPoly_irreducible⟩

abbrev K := AdjoinRoot gcmPoly

noncomputable def φ (a : Block) : K := AdjoinRoot.mk gcmPoly (toPoly a)

theorem gcmPoly_monic : gcmPoly.Monic := by
  unfold gcmPoly
  monicity!

theorem gcmPoly_natDegree : gcmPoly.natDegree = 128 := by
  unfold gcmPoly
  compute_degree!

theorem gcmPoly_degree : gcmPoly.degree = 128 := by
  rw [Polynomial.degree_eq_natDegree gcmPoly_monic.ne_zero, gcmPoly_natDegree]; rfl

theorem φ_xor (a b : Block) : φ (a ^^^ b) = φ a + φ b := by
  unfold φ; rw [toPoly_xor, map_add]

theorem φ_zero : φ 0 = 0 := by
  unfold φ; rw [toPoly_zero, map_zero]

theorem φ_inj (a b : Block) (h : φ a = φ b) : a = b := by
  unfold φ at h
  rw [AdjoinRoot.mk_eq_mk] at h
  have hd : (toPoly a - toPoly b).degree < gcmPoly.degree := by
    rw [gcmPoly_degree]
    have := (Polynomial.degree_lt_iff_coeff_zero (toPoly a - toPoly b) 128).mpr (by
      intro m hm
      have hm' : ¬ m < 128 := by omega
      rw [Polynomial.coeff_sub, coeff_toPoly, coeff_toPoly]; simp [hm'])
    simpa using this
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt h hd
  have h1 : toPoly a = toPoly b := sub_eq_zero.mp h0
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have := congrArg (fun p => p.coeff i) h1
  simp only [coeff_toPoly, hi, true_and] at this
  cases ha : a.getMsbD i <;> cases hb : b.getMsbD i <;> simp_all

theorem φ_ne_zero (a : Block) (h : a ≠ 0) : φ a ≠ 0 := by
  intro h0
  exact h (φ_inj a 0 (by rw [h0, φ_zero]))

theorem φ_gmul (a b : Block) : φ (gmul a b) = φ a * φ b := by
  unfold gmul φ
  have hd : ((toPoly a * toPoly b) %ₘ gcmPoly).degree < 128 := by
    have := Polynomial.degree_modByMonic_lt (toPoly a * toPoly b) gcmPoly_monic
    rwa [gcmPoly_degree] at this
  rw [toPoly_ofPoly _ hd]
  have : AdjoinRoot.mk gcmPoly ((toPoly a * toPoly b) %ₘ gcmPoly) =
      AdjoinRoot.mk gcmPoly (toPoly a * toPoly b) := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div (toPoly a * toPoly b) gcmPoly]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  rw [this, map_mul]

/-! ## the hash polynomial -/
theorem sum_zipIdx {M : Type*} [AddCommMonoid M] {α : Type*} (l : List α) (f : α × ℕ → M) :
    (l.zipIdx.map f).sum = ∑ i : Fin l.length, f (l[i], (i : ℕ)) := by
  have : l.zipIdx = List.ofFn (fun i : Fin l.length => (l[i], (i : ℕ))) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [this, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The polynomial `∑ φ(X[j]) T^(x-j)` over `K`. -/
noncomputable def Pl (l : List Bits) : K[X] :=
  ∑ i : Fin l.length, C (φ (Block.ofBits l[i])) * Polynomial.X ^ (l.length - (i : ℕ))

theorem coeff_Pl (l : List Bits) (k : ℕ) :
    (Pl l).coeff k = if h : 1 ≤ k ∧ k ≤ l.length then φ (Block.ofBits (l[l.length - k]'(by omega))) else 0 := by
  unfold Pl
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨l.length - k, by omega⟩]
    · simp; omega
    · intro j _ hj
      have : k ≠ l.length - (j : ℕ) := by
        intro e; apply hj; apply Fin.ext; simp; omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have : k ≠ l.length - (j : ℕ) := by have := j.2; omega
    simp [this]

theorem ch_getElem (n : ℕ) (hn : 0 < n) : ∀ (i : ℕ) (l : List α) (h : i < (ch n l).length),
    (ch n l)[i] = (l.drop (n * i)).take n := by
  intro i
  induction i with
  | zero =>
    intro l h
    have hne : l ≠ [] := by intro e; subst e; simp [ch_nil] at h
    simp [ch_eq n hn l hne]
  | succ i ih =>
    intro l h
    have hne : l ≠ [] := by intro e; subst e; simp [ch_nil] at h
    have h' := h
    simp only [ch_eq n hn l hne, List.length_cons] at h'
    simp only [ch_eq n hn l hne, List.getElem_cons_succ]
    rw [ih _ (by omega), List.drop_drop]
    congr 2
    rw [Nat.mul_succ]; omega

theorem len_le_blockLen (N : Bits) : N.length ≤ 128 * blockLen 128 N := by
  unfold blockLen
  have := Nat.le_ceil ((N.length : ℚ) / 128)
  have h2 : (N.length : ℚ) ≤ 128 * (⌈(N.length : ℚ) / 128⌉₊ : ℚ) := by
    rw [div_le_iff₀ (by norm_num)] at this; linarith
  exact_mod_cast h2

theorem natDegree_Pl (l : List Bits) : (Pl l).natDegree ≤ l.length := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_Pl, dif_neg (by omega)]

theorem coeff_Pl' (l : List Bits) (i : ℕ) (hi : i < l.length) :
    (Pl l).coeff (l.length - i) = φ (Block.ofBits l[i]) := by
  rw [coeff_Pl, dif_pos (by omega)]
  have e : l.length - (l.length - i) = i := by omega
  simp only [e]

theorem nz_pair (u v : Bits) (hu : u.length = 128) (hv : v.length = 128) (h : u ≠ v) :
    φ (Block.ofBits u) + φ (Block.ofBits v) ≠ 0 := by
  rw [← φ_xor]
  apply φ_ne_zero
  intro h0
  have := BitVec.xor_eq_zero_iff.mp h0
  apply h
  have h2 := congrArg Block.toBits this
  rwa [toBits_ofBits _ hu, toBits_ofBits _ hv] at h2

/-! ## card_msb -/
theorem card_msb (τ : ℕ) (hτ : τ ≤ 128) (T : Bits) (hT : T.length = τ) :
    {w : Block | msb τ w.toBits = T}.ncard = 2 ^ (128 - τ) := by
  let f : List.Vector Bool (128 - τ) → Block := fun Y => Block.ofBits (T ++ Y.1)
  have hlen : ∀ Y : List.Vector Bool (128 - τ), (T ++ Y.1).length = 128 := by
    intro Y; simp [hT, Y.2]; omega
  have hinj : Function.Injective f := by
    intro Y Y' h
    have h1 := congrArg Block.toBits h
    simp only [f] at h1
    rw [toBits_ofBits _ (hlen Y), toBits_ofBits _ (hlen Y')] at h1
    exact Subtype.ext (List.append_cancel_left h1)
  have hset : {w : Block | msb τ w.toBits = T} = Set.range f := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · intro h
      have hd : (w.toBits.drop τ).length = 128 - τ := by simp [length_toBits]
      refine ⟨⟨w.toBits.drop τ, hd⟩, ?_⟩
      simp only [f]
      have : T ++ w.toBits.drop τ = w.toBits := by
        rw [← h]; exact List.take_append_drop τ w.toBits
      rw [this, ofBits_toBits]
    · rintro ⟨Y, rfl⟩
      simp only [f]
      rw [toBits_ofBits _ (hlen Y)]
      simp [msb, hT]
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, card_vector]
  simp

end IOM.T2V.PartU
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
/-! ## PartU: algebra -/
alias card_msb := IOM.T2V.PartU.card_msb

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartU
open IOM IOM.T2V
variable {α : Type*}
open IOM
variable {α : Type*}
open Polynomial
/-! ## counter points -/

/-! ## GHASH of a pair -/
/-- The padded string of `(A, C)`. -/
def TT (A C : Bits) : Bits :=
  A ++ zeros (128 * blockLen 128 A - A.length) ++ C ++ zeros (128 * blockLen 128 C - C.length) ++
    str 64 A.length ++ str 64 C.length

/-- The chunks of `(A, C)`. -/
def Xg (A C : Bits) : List Bits := (TT A C).toChunks 128

theorem length_TT (A C : Bits) : (TT A C).length = 128 * (blockLen 128 A + blockLen 128 C + 1) := by
  have h1 := len_le_blockLen A
  have h2 := len_le_blockLen C
  simp only [TT, List.length_append, zeros, List.length_replicate, length_str]
  omega

theorem Xg_eq (A C : Bits) : Xg A C = ch 128 (TT A C) := toChunks_eq 128 (by norm_num) _

theorem Xg_spec (A C : Bits) :
    (Xg A C).length = blockLen 128 A + blockLen 128 C + 1 ∧ (∀ c ∈ Xg A C, c.length = 128) ∧
      (Xg A C).flatten = TT A C := by
  rw [Xg_eq]
  exact ch_spec 128 (by norm_num) (blockLen 128 A + blockLen 128 C + 1) (TT A C) (by rw [length_TT])

theorem Xg_getElem (A C : Bits) (i : ℕ) (h : i < (Xg A C).length) :
    (Xg A C)[i] = ((TT A C).drop (128 * i)).take 128 := by
  have : (Xg A C)[i] = (ch 128 (TT A C))[i]'(by rw [← Xg_eq]; exact h) := by
    congr 1; exact Xg_eq A C
  rw [this, ch_getElem 128 (by norm_num)]

theorem Xg_last (A C : Bits) :
    (Xg A C)[blockLen 128 A + blockLen 128 C]'(by rw [(Xg_spec A C).1]; omega) =
      str 64 A.length ++ str 64 C.length := by
  rw [Xg_getElem]
  have hl : (A ++ zeros (128 * blockLen 128 A - A.length) ++ C ++
      zeros (128 * blockLen 128 C - C.length)).length = 128 * (blockLen 128 A + blockLen 128 C) := by
    have h1 := len_le_blockLen A
    have h2 := len_le_blockLen C
    simp only [List.length_append, zeros, List.length_replicate]; omega
  have e : TT A C = (A ++ zeros (128 * blockLen 128 A - A.length) ++ C ++
      zeros (128 * blockLen 128 C - C.length)) ++ (str 64 A.length ++ str 64 C.length) := by
    simp [TT]
  rw [e, List.drop_left' hl, List.take_of_length_le (by simp [length_str])]

theorem ghash_eq (L : Block) (A C : Bits) :
    ghash L A C = (Xg A C).foldl (fun Y Xj => gmul L (Y ^^^ Block.ofBits Xj)) 0 := rfl

theorem φ_fold (L : Block) (cs : List Bits) :
    ∀ (Y : Block) (n : ℕ),
    φ (cs.foldl (fun Y Xj => gmul L (Y ^^^ Block.ofBits Xj)) Y) =
      φ L ^ cs.length * φ Y +
        ((cs.zipIdx n).map fun p => φ (Block.ofBits p.1) * φ L ^ (n + cs.length - p.2)).sum := by
  induction cs with
  | nil => intro Y n; simp
  | cons c cs ih =>
    intro Y n
    rw [List.foldl_cons, ih, φ_gmul, φ_xor, List.zipIdx_cons, List.map_cons, List.sum_cons,
      List.length_cons]
    have : ∀ p ∈ cs.zipIdx (n + 1),
        φ (Block.ofBits p.1) * φ L ^ (n + 1 + cs.length - p.2) =
          φ (Block.ofBits p.1) * φ L ^ (n + (cs.length + 1) - p.2) := by
      intro p _; congr 2; omega
    rw [List.map_congr_left this]
    simp only [Nat.add_sub_cancel_left]
    ring

theorem φ_ghash_gen (L : Block) (A C : Bits) :
    φ (ghash L A C) = (Pl (Xg A C)).eval (φ L) := by
  rw [ghash_eq, φ_fold L _ 0 0, φ_zero, mul_zero, zero_add, Pl, Polynomial.eval_finsetSum]
  simp only [Nat.zero_add]
  rw [sum_zipIdx (Xg A C) (fun p => φ (Block.ofBits p.1) * φ L ^ ((Xg A C).length - p.2))]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem len_lt_of_le (n : ℕ) (h : n ≤ 2 ^ 64 - 1) : n < 2 ^ 64 := by omega

/-- The polynomial whose roots are the colliding keys. -/
noncomputable def Qg (A C A' C' : Bits) (c : Block) : K[X] :=
  Pl (Xg A C) + Pl (Xg A' C') + Polynomial.C (φ c)

theorem coeff_Qg (A C A' C' : Bits) (c : Block) (k : ℕ) (hk : 1 ≤ k) :
    (Qg A C A' C' c).coeff k = (Pl (Xg A C)).coeff k + (Pl (Xg A' C')).coeff k := by
  unfold Qg
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega), add_zero]

theorem natDegree_Qg (A C A' C' : Bits) (ℓA : ℕ)
    (hℓ : blockLen 128 A + blockLen 128 C ≤ ℓA) (hℓ' : blockLen 128 A' + blockLen 128 C' ≤ ℓA)
    (c : Block) : (Qg A C A' C' c).natDegree ≤ ℓA + 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_Qg _ _ _ _ _ _ (by omega)]
  have h1 := natDegree_Pl (Xg A C)
  have h2 := natDegree_Pl (Xg A' C')
  rw [(Xg_spec A C).1] at h1
  rw [(Xg_spec A' C').1] at h2
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]

theorem Qg_ne_zero (A C A' C' : Bits)
    (hA : A.length ≤ 2 ^ 64 - 1) (hC : C.length ≤ 2 ^ 64 - 1)
    (hA' : A'.length ≤ 2 ^ 64 - 1) (hC' : C'.length ≤ 2 ^ 64 - 1)
    (hne : (A, C) ≠ (A', C')) (c : Block) : Qg A C A' C' c ≠ 0 := by
  obtain ⟨hl1, hc1, hf1⟩ := Xg_spec A C
  obtain ⟨hl2, hc2, hf2⟩ := Xg_spec A' C'
  by_cases hlen : A.length = A'.length ∧ C.length = C'.length
  · have hbA : blockLen 128 A = blockLen 128 A' := by unfold blockLen; rw [hlen.1]
    have hbC : blockLen 128 C = blockLen 128 C' := by unfold blockLen; rw [hlen.2]
    have hT : TT A C ≠ TT A' C' := by
      intro h
      apply hne
      unfold TT at h
      rw [hlen.1, hlen.2, hbA, hbC] at h
      have h3 := List.append_cancel_right (List.append_cancel_right
        (List.append_cancel_right h))
      obtain ⟨h4, h5⟩ := List.append_inj h3 (by simp [zeros, hlen.1, hbA])
      rw [Prod.mk.injEq]
      exact ⟨List.append_cancel_right h4, h5⟩
    have hX : Xg A C ≠ Xg A' C' := by
      intro h; apply hT; rw [← hf1, ← hf2, h]
    have : ∃ i, ∃ (h1 : i < (Xg A C).length) (h2 : i < (Xg A' C').length),
        (Xg A C)[i] ≠ (Xg A' C')[i] := by
      by_contra hcon
      apply hX
      apply List.ext_getElem (by rw [hl1, hl2, hbA, hbC])
      intro i h1 h2
      by_contra hn
      exact hcon ⟨i, h1, h2, hn⟩
    obtain ⟨i, h1, h2, hi⟩ := this
    intro h0
    have hk := congrArg (fun p => p.coeff ((Xg A C).length - i)) h0
    simp only [Polynomial.coeff_zero] at hk
    rw [coeff_Qg _ _ _ _ _ _ (by omega), coeff_Pl' _ _ h1] at hk
    have e : (Xg A C).length - i = (Xg A' C').length - i := by rw [hl1, hl2, hbA, hbC]
    rw [e, coeff_Pl' _ _ h2] at hk
    exact nz_pair _ _ (hc1 _ (List.getElem_mem h1)) (hc2 _ (List.getElem_mem h2)) hi hk
  · intro h0
    have hk := congrArg (fun p => p.coeff 1) h0
    simp only [Polynomial.coeff_zero] at hk
    rw [coeff_Qg _ _ _ _ _ _ le_rfl] at hk
    have a1 := coeff_Pl' (Xg A C) (blockLen 128 A + blockLen 128 C) (by omega)
    have a2 := coeff_Pl' (Xg A' C') (blockLen 128 A' + blockLen 128 C') (by omega)
    have e1 : (Xg A C).length - (blockLen 128 A + blockLen 128 C) = 1 := by omega
    have e2 : (Xg A' C').length - (blockLen 128 A' + blockLen 128 C') = 1 := by omega
    rw [e1] at a1
    rw [e2] at a2
    rw [a1, a2] at hk
    have l1 := Xg_last A C
    have l2 := Xg_last A' C'
    simp only [l1, l2] at hk
    refine nz_pair _ _ (by simp [length_str]) (by simp [length_str]) ?_ hk
    intro he
    apply hlen
    have h64 : ∀ n n' : ℕ, n < 2 ^ 64 → n' < 2 ^ 64 → str 64 n = str 64 n' → n = n' := by
      intro n n' hn hn' h
      have := congrArg int h
      rw [int_str, int_str, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] at this
      exact this
    obtain ⟨s1, s2⟩ := List.append_inj he (by simp [length_str])
    exact ⟨h64 _ _ (len_lt_of_le _ hA) (len_lt_of_le _ hA') s1,
      h64 _ _ (len_lt_of_le _ hC) (len_lt_of_le _ hC') s2⟩

/-- The root bound for pairs. -/
theorem root_bound_gen (A C A' C' : Bits) (ℓA : ℕ)
    (hA : A.length ≤ 2 ^ 64 - 1) (hC : C.length ≤ 2 ^ 64 - 1)
    (hA' : A'.length ≤ 2 ^ 64 - 1) (hC' : C'.length ≤ 2 ^ 64 - 1)
    (hne : (A, C) ≠ (A', C'))
    (hℓ : blockLen 128 A + blockLen 128 C ≤ ℓA) (hℓ' : blockLen 128 A' + blockLen 128 C' ≤ ℓA)
    (c : Block) :
    {L : Block | ghash L A C ^^^ ghash L A' C' ^^^ c = 0}.ncard ≤ ℓA + 1 := by
  classical
  set S : Set Block := {L : Block | ghash L A C ^^^ ghash L A' C' ^^^ c = 0} with hS
  have hQ0 := Qg_ne_zero A C A' C' hA hC hA' hC' hne c
  have himg : φ '' S ⊆ ↑(Qg A C A' C' c).roots.toFinset := by
    rintro _ ⟨L, hL, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ0,
      Polynomial.IsRoot.def]
    have h1 : φ (ghash L A C ^^^ ghash L A' C' ^^^ c) = 0 := by
      have : ghash L A C ^^^ ghash L A' C' ^^^ c = 0 := hL
      rw [this, φ_zero]
    rw [φ_xor, φ_xor, φ_ghash_gen, φ_ghash_gen] at h1
    unfold Qg
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    exact h1
  have hinj : Set.InjOn φ S := fun a _ b _ h => φ_inj a b h
  calc S.ncard = (φ '' S).ncard := hinj.ncard_image.symm
    _ ≤ (↑(Qg A C A' C' c).roots.toFinset : Set K).ncard :=
        Set.ncard_le_ncard himg (Finset.finite_toSet _)
    _ = (Qg A C A' C' c).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (Qg A C A' C' c).roots.card := Multiset.toFinset_card_le _
    _ ≤ (Qg A C A' C' c).natDegree := Polynomial.card_roots' _
    _ ≤ ℓA + 1 := natDegree_Qg A C A' C' ℓA hℓ hℓ' c

theorem ghash_axu (τ : ℕ) (hτ : τ ≤ 128) (A C A' C' : Bits) (ℓA : ℕ)
    (hA : A.length ≤ 2 ^ 64 - 1) (hC : C.length ≤ 2 ^ 64 - 1)
    (hA' : A'.length ≤ 2 ^ 64 - 1) (hC' : C'.length ≤ 2 ^ 64 - 1)
    (hne : (A, C) ≠ (A', C'))
    (hℓ : blockLen 128 A + blockLen 128 C ≤ ℓA) (hℓ' : blockLen 128 A' + blockLen 128 C' ≤ ℓA)
    (v : Bits) :
    {L : Block | msb τ (ghash L A C ^^^ ghash L A' C').toBits = v}.ncard * 2 ^ τ ≤
      (ℓA + 1) * 2 ^ 128 := by
  classical
  by_cases hv : v.length = τ
  · set W : Set Block := {w : Block | msb τ w.toBits = v} with hW
    have hWc := IOM.T2V.PartU.card_msb τ hτ v hv
    have hWfin : W.Finite := Set.toFinite W
    let S : Block → Set Block := fun c => {L : Block | ghash L A C ^^^ ghash L A' C' ^^^ c = 0}
    have hsub : {L : Block | msb τ (ghash L A C ^^^ ghash L A' C').toBits = v} ⊆
        ↑(hWfin.toFinset.biUnion fun c => (Set.toFinite (S c)).toFinset) := by
      intro L hL
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨ghash L A C ^^^ ghash L A' C', ?_, ?_⟩
      · rw [Set.Finite.mem_toFinset]; exact hL
      · rw [Set.Finite.mem_toFinset]
        show ghash L A C ^^^ ghash L A' C' ^^^ (ghash L A C ^^^ ghash L A' C') = 0
        exact BitVec.xor_self
    have hcard : {L : Block | msb τ (ghash L A C ^^^ ghash L A' C').toBits = v}.ncard ≤
        2 ^ (128 - τ) * (ℓA + 1) := by
      calc {L : Block | msb τ (ghash L A C ^^^ ghash L A' C').toBits = v}.ncard
          ≤ (hWfin.toFinset.biUnion fun c => (Set.toFinite (S c)).toFinset).card := by
            rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub
        _ ≤ ∑ c ∈ hWfin.toFinset, ((Set.toFinite (S c)).toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ c ∈ hWfin.toFinset, (ℓA + 1) := by
            apply Finset.sum_le_sum
            intro c _
            rw [← Set.ncard_eq_toFinset_card]
            exact root_bound_gen A C A' C' ℓA hA hC hA' hC' hne hℓ hℓ' c
        _ = W.ncard * (ℓA + 1) := by
            rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hWfin]
        _ = 2 ^ (128 - τ) * (ℓA + 1) := by rw [hWc]
    calc {L : Block | msb τ (ghash L A C ^^^ ghash L A' C').toBits = v}.ncard * 2 ^ τ
        ≤ 2 ^ (128 - τ) * (ℓA + 1) * 2 ^ τ := Nat.mul_le_mul_right _ hcard
      _ = (ℓA + 1) * 2 ^ 128 := by
          have : (2 : ℕ) ^ 128 = 2 ^ (128 - τ) * 2 ^ τ := by
            rw [← pow_add]; congr 1; omega
          rw [this]; ring
  · have : {L : Block | msb τ (ghash L A C ^^^ ghash L A' C').toBits = v} = ∅ := by
      ext L
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hv
      rw [← h]
      simp [msb, length_toBits]
      omega
    rw [this]; simp

end IOM.T2V.PartU
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
alias ghash_axu := IOM.T2V.PartU.ghash_axu

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartU
open IOM IOM.T2V
variable {α : Type*}
open IOM
variable {α : Type*}
open Polynomial
/-! ## msb_xor -/
theorem msb_xor (τ : ℕ) (u w : Block) :
    msb τ (u ^^^ w).toBits = xorBits (msb τ u.toBits) (msb τ w.toBits) := by
  unfold msb xorBits
  rw [toBits_xor]
  unfold xorBits
  rw [List.take_zipWith]

end IOM.T2V.PartU
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
alias msb_xor := IOM.T2V.PartU.msb_xor

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartU
open IOM IOM.T2V
variable {α : Type*}
open IOM
variable {α : Type*}
open Polynomial
/-! ## pts_nodup -/
theorem inc_iter_inj (X : Block) (j j' : ℕ) (hj : j < 2 ^ 32) (hj' : j' < 2 ^ 32)
    (h : inc^[j] X = inc^[j'] X) : j = j' := by
  rw [inc_iterate, inc_iterate] at h
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  have hl : ∀ k, (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
    intro k; simp [hA, length_str]
  have h1 := congrArg Block.toBits h
  rw [toBits_ofBits _ (hl j), toBits_ofBits _ (hl j')] at h1
  have e2 := (List.append_inj h1 rfl).2
  have h2 := congrArg int e2
  rw [int_str, int_str, Nat.mod_mod, Nat.mod_mod] at h2
  have := Nat.ModEq.add_left_cancel' (int (lsb 32 X.toBits)) h2
  rw [Nat.ModEq, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this
  exact this

theorem pts_nodup (L : Block) (N : Bits) (m : ℕ) (hm : m ≤ 2 ^ 32 - 2) : (pts L N m).Nodup := by
  unfold pts
  refine List.Nodup.map_on ?_ List.nodup_range
  intro j hj j' hj' h
  rw [List.mem_range] at hj hj'
  exact inc_iter_inj _ j j' (by omega) (by omega) h

end IOM.T2V.PartU
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
alias pts_nodup := IOM.T2V.PartU.pts_nodup

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartS
open IOM IOM.T2V
/-! ### GCM from the queried blocks -/
theorem pts_eq (L : Block) (N : Bits) (m : ℕ) :
    pts L N m = initCounter L N :: (List.range m).map fun j => inc^[j + 1] (initCounter L N) := by
  unfold pts
  rw [List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem encReply_eq_gcmEnc (τ : ℕ) (F : Block → Block) (N A M : Bits) :
    encReply τ (F 0) (((pts (F 0) N (blockLen 128 M)).map F).headD 0)
        ((pts (F 0) N (blockLen 128 M)).map F).tail A M = gcmEnc τ F N A M := by
  rw [pts_eq]
  simp only [List.map_cons, List.headD_cons, List.tail_cons, List.map_map]
  rfl

theorem gcmDec_ne_none_iff (τ : ℕ) (E : Block → Block) (N A C T : Bits) :
    gcmDec τ E N A C T ≠ none ↔
      decValid τ (E 0) (E (initCounter (E 0) N)) N A C T = true := by
  unfold gcmDec decValid decDom
  by_cases hd : (1 ≤ N.length ∧ N.length ≤ 2 ^ 64 - 1 ∧ A.length ≤ 2 ^ 64 - 1 ∧
      C.length ≤ 128 * (2 ^ 32 - 2))
  · have hd' : ¬ ¬ (1 ≤ N.length ∧ N.length ≤ 2 ^ 64 - 1 ∧ A.length ≤ 2 ^ 64 - 1 ∧
      C.length ≤ 128 * (2 ^ 32 - 2)) := not_not.mpr hd
    rw [if_neg hd']
    by_cases hT : T = msb τ (E (initCounter (E 0) N) ^^^ ghash (E 0) A C).toBits
    · have : ¬ (T ≠ msb τ (E (initCounter (E 0) N) ^^^ ghash (E 0) A C).toBits) := not_not.mpr hT
      simp only [if_neg this]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff, decide_eq_true_eq]
      exact ⟨hd, hT⟩
    · simp only [if_pos hT]
      simp only [ne_eq, not_true_eq_false, false_iff, decide_eq_true_eq, not_and]
      intro _ h; exact hT h
  · rw [if_pos hd]
    simp only [ne_eq, not_true_eq_false, false_iff, decide_eq_true_eq, not_and]
    intro h; exact absurd h hd

/-! ### Good and its reply-irrelevance -/
theorem getElem_fst_irrel (h : Hist) (x : AuthQuery) (r r' : AuthReply) (i : ℕ)
    (hi : i < (h ++ [(x, r)]).length) (hi' : i < (h ++ [(x, r')]).length) :
    (h ++ [(x, r)])[i].1 = (h ++ [(x, r')])[i].1 := by
  simp only [List.getElem_append]
  split_ifs with hh
  · rfl
  · simp

theorem getElem_irrel (h : Hist) (x : AuthQuery) (r r' : AuthReply) (i : ℕ)
    (hi : i < (h ++ [(x, r)]).length) (hi' : i < (h ++ [(x, r')]).length) (hl : i < h.length) :
    (h ++ [(x, r)])[i] = (h ++ [(x, r')])[i] := by
  simp only [List.getElem_append_left hl]

theorem ok_reply_irrel (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (x : AuthQuery) (r r' : AuthReply)
    (hg : AuthTranscriptOk τ q q' σ ℓN ℓA (h ++ [(x, r)])) :
    AuthTranscriptOk τ q q' σ ℓN ℓA (h ++ [(x, r')]) := by
  unfold AuthTranscriptOk at hg ⊢
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil] at hg ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hg
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ?_⟩
  intro i j hi hj hij N A M C T h1 h2
  have hi0 : i < h.length := by
    simp only [List.length_append, List.length_singleton] at hj
    omega
  have hi1 : i < (h ++ [(x, r)]).length := by simp only [List.length_append, List.length_singleton]; omega
  have hj1 : j < (h ++ [(x, r)]).length := by
    simp only [List.length_append, List.length_singleton] at hj ⊢; omega
  have e1 := getElem_irrel h x r r' i hi1 hi hi0
  have e2 := getElem_fst_irrel h x r r' j hj1 hj
  have := a10 i j (by omega) (by omega) hij N A M C T (by rw [e1]; exact h1) (by rw [e1]; exact h2)
  rw [← e2]; exact this

theorem good_reply_irrel (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (x : AuthQuery) (r r' : AuthReply)
    (hg : Good τ q q' σ ℓN ℓA (h ++ [(x, r)])) :
    Good τ q q' σ ℓN ℓA (h ++ [(x, r')]) :=
  ok_reply_irrel τ q q' σ ℓN ℓA h x r r' hg

theorem ok_append_left (τ q q' σ ℓN ℓA : ℕ) (h l : Hist)
    (hg : AuthTranscriptOk τ q q' σ ℓN ℓA (h ++ l)) :
    AuthTranscriptOk τ q q' σ ℓN ℓA h := by
  unfold AuthTranscriptOk at hg ⊢
  simp only [List.filterMap_append, List.length_append, List.map_append, List.sum_append,
    List.mem_append, List.nodup_append] at hg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hg
  refine ⟨by omega, by omega, by omega, fun x hx => a4 x (Or.inl hx), fun y hy => a5 y (Or.inl hy),
    a6.1, fun x hx => a7 x (Or.inl hx), fun y hy => a8 y (Or.inl hy), a9.1, ?_⟩
  intro i j hi hj hij N A M C T h1 h2
  have := a10 i j (by omega) (by omega) hij N A M C T (by simpa [List.getElem_append_left hi] using h1)
    (by simpa [List.getElem_append_left hi] using h2)
  simpa [List.getElem_append_left hj] using this

theorem good_append_left (τ q q' σ ℓN ℓA : ℕ) (h l : Hist) (hg : Good τ q q' σ ℓN ℓA (h ++ l)) :
    Good τ q q' σ ℓN ℓA h :=
  ok_append_left τ q q' σ ℓN ℓA h l hg

theorem mem_encRecs (h : Hist) (e : Bits × Bits × Bits × Bits × Bits) (he : e ∈ encRecs h) :
    ((Sum.inl (e.1, e.2.1, e.2.2.1) : AuthQuery),
      (Sum.inl (e.2.2.2.1, e.2.2.2.2) : AuthReply)) ∈ h := by
  induction h with
  | nil => simp [encRecs] at he
  | cons a t ih =>
    obtain ⟨q, r⟩ := a
    rcases q with ⟨N, A, M⟩ | y
    · rcases r with ⟨C, T⟩ | o
      · simp only [encRecs, List.mem_cons] at he
        rcases he with he | he
        · subst he; simp
        · exact List.mem_cons_of_mem _ (ih he)
      · simp only [encRecs] at he
        exact List.mem_cons_of_mem _ (ih he)
    · simp only [encRecs] at he
      exact List.mem_cons_of_mem _ (ih he)

theorem good_dec (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (y : Bits × Bits × Bits × Bits)
    (hg : Good τ q q' σ ℓN ℓA (h ++ [(.inr y, .inr none)])) :
    ∀ e ∈ encRecs h, (e.1, e.2.1, e.2.2.2.1, e.2.2.2.2) ≠ y := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hg
  intro e he heq
  have hm := mem_encRecs h e he
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hm
  have hi' : i < (h ++ [((Sum.inr y : AuthQuery), (Sum.inr none : AuthReply))]).length := by
    simp only [List.length_append]; omega
  have hj' : h.length < (h ++ [((Sum.inr y : AuthQuery), (Sum.inr none : AuthReply))]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  have := a10 i h.length hi' hj' (by simpa using hi)
    e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
    (by rw [List.getElem_append_left hi, hie]) (by rw [List.getElem_append_left hi, hie])
  apply this
  simp [heq]

/-! ### sim_queries_le -/
theorem good_nil (τ q q' σ ℓN ℓA : ℕ) : Good τ q q' σ ℓN ℓA [] := by
  unfold Good AuthTranscriptOk
  simp

/-- The budget used by a history. -/
def cost (h : Hist) : ℕ :=
  ((h.filterMap fun z => z.1.getLeft?).map fun x => blockLen 128 x.2.2).sum +
    (h.filterMap fun z => z.1.getLeft?).length + (h.filterMap fun z => z.1.getRight?).length

theorem cost_le (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (hg : Good τ q q' σ ℓN ℓA h) :
    cost h ≤ σ + q + q' := by
  obtain ⟨a1, a2, a3, _⟩ := hg
  unfold cost
  omega

theorem cost_snoc_inl (h : Hist) (N A M : Bits) (r : AuthReply) :
    cost (h ++ [(Sum.inl (N, A, M), r)]) = cost h + blockLen 128 M + 1 := by
  unfold cost
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Sum.getLeft?_inl,
    Sum.getRight?_inl, List.map_append, List.sum_append, List.length_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  omega

theorem cost_snoc_inr (h : Hist) (y : Bits × Bits × Bits × Bits) (r : AuthReply) :
    cost (h ++ [(Sum.inr y, r)]) = cost h + 1 := by
  unfold cost
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Sum.getLeft?_inr,
    Sum.getRight?_inr, List.map_append, List.sum_append, List.length_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
  omega

theorem queryList_paths (K : ℕ) (xs : List Block) (k : List Block → OracleAdv Block Block)
    (b0 : List (Block × Block))
    (hk : ∀ ys b', ys.length = xs.length → b'.length = b0.length + xs.length →
      OracleAdv.AllPaths (fun _ _ => True) (fun b => b.length ≤ K) b' (k ys)) :
    OracleAdv.AllPaths (fun _ _ => True) (fun b => b.length ≤ K) b0 (queryList xs k) := by
  induction xs generalizing b0 k with
  | nil => exact hk [] b0 rfl (by simp)
  | cons x xs ih =>
    simp only [queryList, OracleAdv.AllPaths]
    intro r _
    apply ih
    intro ys b' hys hb'
    apply hk (r :: ys) b' (by simp [hys])
    simp only [List.length_append, List.length_singleton] at hb'
    simp only [List.length_cons]
    omega

theorem sim_paths (τ q q' σ ℓN ℓA : ℕ) (L : Block) (K : ℕ) (A : AuthAdv) :
    ∀ (h : Hist) (b0 : List (Block × Block)), Good τ q q' σ ℓN ℓA h →
      b0.length + (σ + q + q') ≤ K + cost h →
      OracleAdv.AllPaths (fun _ _ => True) (fun b => b.length ≤ K) b0
        (sim τ q q' σ ℓN ℓA L A h) := by
  induction A with
  | ret b =>
    intro h b0 hg hb
    have := cost_le τ q q' σ ℓN ℓA h hg
    simp only [sim, OracleAdv.AllPaths]
    omega
  | sample p k ih =>
    intro h b0 hg hb
    simp only [sim, OracleAdv.AllPaths]
    intro i _
    exact ih i h b0 hg hb
  | query x k ih =>
    intro h b0 hg hb
    have hc := cost_le τ q q' σ ℓN ℓA h hg
    rw [sim.eq_def]
    dsimp only
    by_cases hguard : Guard τ q q' σ ℓN ℓA h x
    · rw [if_pos hguard]
      rcases x with ⟨N, A, M⟩ | y
      · apply queryList_paths
        intro ys b' hys hb'
        have hg' := good_reply_irrel τ q q' σ ℓN ℓA h _ _
          (Sum.inl (encReply τ L (ys.headD 0) ys.tail A M)) hguard
        apply ih _ _ _ hg'
        rw [cost_snoc_inl]
        have hl : (pts L N (blockLen 128 M)).length = blockLen 128 M + 1 := by
          simp [pts]
        omega
      · simp only [OracleAdv.AllPaths]
        intro r _
        have hg' := good_reply_irrel τ q q' σ ℓN ℓA h _ _ (Sum.inr none) hguard
        have hc' := cost_le τ q q' σ ℓN ℓA _ hg'
        have hcs := cost_snoc_inr h y (Sum.inr none)
        split_ifs with hv
        · simp only [OracleAdv.AllPaths]
          simp only [List.length_append, List.length_singleton]
          omega
        · apply ih _ _ _ hg'
          simp only [List.length_append, List.length_singleton]
          omega
    · rw [if_neg hguard]
      simp only [OracleAdv.AllPaths]
      have := cost_le τ q q' σ ℓN ℓA h hg
      omega

theorem sim_queries_le (τ q q' σ ℓN ℓA : ℕ) (A : AuthAdv) :
    (simAdv τ q q' σ ℓN ℓA A).AllPaths (fun _ _ => True) (fun h => h.length ≤ 1 + σ + q + q') [] := by
  simp only [simAdv, OracleAdv.AllPaths]
  intro r _
  apply sim_paths τ q q' σ ℓN ℓA r _ A [] _ (good_nil τ q q' σ ℓN ℓA)
  simp [cost]
  omega

end IOM.T2V.PartS
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
/-! ## PartS: the permutation world and the query count -/
alias sim_queries_le := IOM.T2V.PartS.sim_queries_le

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartS
open IOM IOM.T2V
/-! ### advAuth_le_sim -/
theorem run_ret (O : Block → PMF Block) (b : Bool) :
    (OracleAdv.ret b : OracleAdv Block Block).run O = PMF.pure b := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.pure_map]

theorem run_query (f : Block → Block) (x : Block) (k : Block → OracleAdv Block Block) :
    (OracleAdv.query x k).run (fun y => PMF.pure (f y)) =
      (k (f x)).run (fun y => PMF.pure (f y)) := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.pure_map, PMF.pure_bind]

theorem run_sample (O : Block → PMF Block) (p : PMF ℕ) (k : ℕ → OracleAdv Block Block) :
    (OracleAdv.sample p k).run O = p.bind fun i => (k i).run O := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.map_bind]

theorem run_queryList (f : Block → Block) (xs : List Block) (k : List Block → OracleAdv Block Block) :
    (queryList xs k).run (fun y => PMF.pure (f y)) = (k (xs.map f)).run (fun y => PMF.pure (f y)) := by
  induction xs generalizing k with
  | nil => simp [queryList]
  | cons x xs ih =>
    simp only [queryList, run_query, ih, List.map_cons]

theorem sim_sample (τ q q' σ ℓN ℓA : ℕ) (L : Block) (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist) :
    sim τ q q' σ ℓN ℓA L (.sample p k) h = .sample p fun i => sim τ q q' σ ℓN ℓA L (k i) h := by
  rw [sim.eq_def]

theorem sim_enc (τ q q' σ ℓN ℓA : ℕ) (L : Block) (N A M : Bits) (k : AuthReply → AuthAdv)
    (h : Hist) (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) :
    sim τ q q' σ ℓN ℓA L (.query (.inl (N, A, M)) k) h =
      queryList (pts L N (blockLen 128 M)) fun vs =>
        sim τ q q' σ ℓN ℓA L (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
          (h ++ [(.inl (N, A, M), .inl (encReply τ L (vs.headD 0) vs.tail A M))]) := by
  rw [sim.eq_def]
  dsimp only
  rw [if_pos hg]

theorem sim_dec (τ q q' σ ℓN ℓA : ℕ) (L : Block) (N A C T : Bits) (k : AuthReply → AuthAdv)
    (h : Hist) (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    sim τ q q' σ ℓN ℓA L (.query (.inr (N, A, C, T)) k) h =
      .query (initCounter L N) fun e0 =>
        if decValid τ L e0 N A C T then .ret true
        else sim τ q q' σ ℓN ℓA L (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) := by
  rw [sim.eq_def]
  dsimp only
  rw [if_pos hg]

theorem forged_stays (τ : ℕ) (E : Block → Block) (A : AuthAdv) :
    ∀ s : AuthState, s.forged = true →
      ∀ z ∈ (A.runState (authOracle τ E) s).support, z.2.forged = true := by
  induction A with
  | ret b =>
    intro s hs z hz
    simp only [OracleAdv.runState, PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]; exact hs
  | sample p k ih =>
    intro s hs z hz
    simp only [OracleAdv.runState, PMF.mem_support_bind_iff] at hz
    obtain ⟨i, _, hi⟩ := hz
    exact ih i s hs z hi
  | query x k ih =>
    intro s hs z hz
    simp only [OracleAdv.runState, PMF.mem_support_bind_iff] at hz
    obtain ⟨rs, hrs, hz⟩ := hz
    have hf : rs.2.forged = true := by
      rcases x with ⟨N, A, M⟩ | ⟨N, A, C, T⟩
      · simp only [authOracle, PMF.support_pure, Set.mem_singleton_iff] at hrs
        rw [hrs]; exact hs
      · simp only [authOracle, PMF.support_pure, Set.mem_singleton_iff] at hrs
        rw [hrs]; simp [hs]
    exact ih rs.1 rs.2 hf z hz

theorem forged_one (τ : ℕ) (E : Block → Block) (A : AuthAdv) (s : AuthState) (hs : s.forged = true) :
    (A.runState (authOracle τ E) s).toOuterMeasure {z | z.2.forged = true} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro z hz
  exact forged_stays τ E A s hs z hz

theorem allPathsDet_exists (O : AuthQuery → AuthReply) (Q : Hist → Prop) (A : AuthAdv) :
    ∀ h : Hist, OracleAdv.AllPathsDet O Q h A → ∃ l, Q (h ++ l) := by
  induction A with
  | ret b => intro h h1; exact ⟨[], by simpa [OracleAdv.AllPathsDet] using h1⟩
  | query x k ih =>
    intro h h1
    obtain ⟨l, hl⟩ := ih _ (h ++ [(x, O x)]) h1
    exact ⟨(x, O x) :: l, by simpa using hl⟩
  | sample p k ih =>
    intro h h1
    obtain ⟨i, hi⟩ := p.support_nonempty
    exact ih i h (h1 i hi)

theorem guard_of_reach (τ q q' σ ℓN ℓA : ℕ) (P : Block → Block) (x : AuthQuery)
    (k : AuthReply → AuthAdv) (h : Hist)
    (hr : OracleAdv.AllPathsDet (authReply τ P) (Good τ q q' σ ℓN ℓA) h (.query x k)) :
    Guard τ q q' σ ℓN ℓA h x := by
  have h1 : OracleAdv.AllPathsDet (authReply τ P) (Good τ q q' σ ℓN ℓA)
      (h ++ [(x, authReply τ P x)]) (k (authReply τ P x)) := hr
  obtain ⟨l, hl⟩ := allPathsDet_exists _ _ _ _ h1
  have h2 := good_append_left τ q q' σ ℓN ℓA _ l hl
  exact good_reply_irrel τ q q' σ ℓN ℓA h x _ _ h2

theorem encRecs_append (h l : Hist) : encRecs (h ++ l) = encRecs h ++ encRecs l := by
  induction h with
  | nil => simp [encRecs]
  | cons a t ih =>
    obtain ⟨q, r⟩ := a
    rcases q with ⟨N, A, M⟩ | y
    · rcases r with ⟨C, T⟩ | o
      · simp [encRecs, ih]
      · simp [encRecs, ih]
    · simp [encRecs, ih]

theorem main_aux (τ q q' σ ℓN ℓA : ℕ) (P : Equiv.Perm Block) (A : AuthAdv) :
    ∀ (h : Hist) (s : AuthState), s.forged = false →
      s.returned = (encRecs h).map (fun e => (e.1, e.2.1, e.2.2.2.1, e.2.2.2.2)) →
      OracleAdv.AllPathsDet (authReply τ P) (Good τ q q' σ ℓN ℓA) h A →
      (A.runState (authOracle τ P) s).toOuterMeasure {z | z.2.forged = true} ≤
        ((sim τ q q' σ ℓN ℓA (P 0) A h).run fun x => PMF.pure (P x)) true := by
  induction A with
  | ret b =>
    intro h s hf hr hreach
    simp only [OracleAdv.runState]
    rw [PMF.toOuterMeasure_pure_apply]
    simp [hf]
  | sample p k ih =>
    intro h s hf hr hreach
    rw [OracleAdv.runState, PMF.toOuterMeasure_bind_apply, sim_sample, run_sample, PMF.bind_apply]
    apply ENNReal.tsum_le_tsum
    intro i
    by_cases hi : i ∈ p.support
    · exact mul_le_mul' le_rfl (ih i h s hf hr (hreach i hi))
    · have : p i = 0 := by
        by_contra hne
        exact hi (PMF.mem_support_iff _ _ |>.mpr hne)
      simp [this]
  | query x k ih =>
    intro h s hf hr hreach
    have hg : Guard τ q q' σ ℓN ℓA h x := guard_of_reach τ q q' σ ℓN ℓA P x k h hreach
    rcases x with ⟨N, A, M⟩ | ⟨N, A, C, T⟩
    · rw [sim_enc τ q q' σ ℓN ℓA (P 0) N A M k h hg, run_queryList]
      rw [encReply_eq_gcmEnc τ P N A M]
      simp only [OracleAdv.runState, authOracle, PMF.pure_bind]
      have hg' : Good τ q q' σ ℓN ℓA (h ++ [(Sum.inl (N, A, M), Sum.inl (gcmEnc τ P N A M))]) :=
        good_reply_irrel τ q q' σ ℓN ℓA h _ _ _ hg
      refine ih _ _ _ hf ?_ hreach
      rw [encRecs_append, hr]
      simp [encRecs]
    · have hnt := good_dec τ q q' σ ℓN ℓA h (N, A, C, T) hg
      rw [sim_dec τ q q' σ ℓN ℓA (P 0) N A C T k h hg, run_query]
      have hreach' : OracleAdv.AllPathsDet (authReply τ P) (Good τ q q' σ ℓN ℓA)
          (h ++ [(Sum.inr (N, A, C, T), Sum.inr (gcmDec τ P N A C T))])
          (k (Sum.inr (gcmDec τ P N A C T))) := hreach
      simp only [OracleAdv.runState, authOracle, PMF.pure_bind]
      by_cases hv : decValid τ (P 0) (P (initCounter (P 0) N)) N A C T = true
      · rw [if_pos hv, run_ret, PMF.pure_apply_self]
        have hz : gcmDec τ P N A C T ≠ none := (gcmDec_ne_none_iff τ P N A C T).mpr hv
        have hnm : (N, A, C, T) ∉ s.returned := by
          rw [hr]
          intro hm
          obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
          exact hnt e he heq
        have hforged : (s.forged || ((gcmDec τ (⇑P) N A C T).isSome &&
            !decide ((N, A, C, T) ∈ s.returned))) = true := by
          have : (gcmDec τ (⇑P) N A C T).isSome = true := by
            cases hh : gcmDec τ (⇑P) N A C T
            · exact absurd hh hz
            · rfl
          simp [this, hnm]
        rw [forged_one τ P _ _ hforged]
      · have hz : gcmDec τ P N A C T = none := by
          by_contra hne
          exact hv ((gcmDec_ne_none_iff τ P N A C T).mp hne)
        rw [if_neg hv]
        rw [hz] at hreach' ⊢
        have := ih (Sum.inr none) (h ++ [(Sum.inr (N, A, C, T), Sum.inr none)])
          { s with forged := s.forged || ((none : Option Bits).isSome &&
            !decide ((N, A, C, T) ∈ s.returned)) } (by simp [hf]) ?_ hreach'
        · exact this
        · rw [encRecs_append]
          simp [encRecs, hr]

theorem advAuth_le_sim (τ : ℕ) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv)
    (hA : AuthResources τ q q' σ ℓN ℓA A) :
    advAuth τ randPerm A ≤
      prOne ((PMF.uniformOfFintype (Equiv.Perm Block)).bind fun π =>
        (simAdv τ q q' σ ℓN ℓA A).run fun x => PMF.pure (π x)) := by
  unfold advAuth randPerm prOne
  rw [PMF.bind_map]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro π
  apply mul_le_mul' le_rfl
  have := main_aux τ q q' σ ℓN ℓA π A [] ⟨[], false⟩ rfl (by simp [encRecs]) (hA π)
  simpa [simAdv, run_query] using this

end IOM.T2V.PartS
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
alias advAuth_le_sim := IOM.T2V.PartS.advAuth_le_sim

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartD
open IOM IOM.T2V
/-! ## Running against a deterministic oracle -/
theorem run_ret (O : Block → PMF Block) (b : Bool) :
    (OracleAdv.ret b : OracleAdv Block Block).run O = PMF.pure b := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.pure_map]

theorem run_query (f : Block → Block) (x : Block) (k : Block → OracleAdv Block Block) :
    (OracleAdv.query x k).run (fun y => PMF.pure (f y)) =
      (k (f x)).run (fun y => PMF.pure (f y)) := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.pure_map, PMF.pure_bind]

theorem run_sample (O : Block → PMF Block) (p : PMF ℕ) (k : ℕ → OracleAdv Block Block) :
    (OracleAdv.sample p k).run O = p.bind fun i => (k i).run O := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.map_bind]

theorem run_queryList (f : Block → Block) (xs : List Block) (k : List Block → OracleAdv Block Block) :
    (queryList xs k).run (fun y => PMF.pure (f y)) = (k (xs.map f)).run (fun y => PMF.pure (f y)) := by
  induction xs generalizing k with
  | nil => simp [queryList]
  | cons x xs ih =>
    simp only [queryList, run_query, ih, List.map_cons]

/-- `Pr[B ⇒ 1]` against the deterministic oracle `F`. -/
noncomputable def W (F : Block → Block) (B : OracleAdv Block Block) : ENNReal :=
  (B.run fun x => PMF.pure (F x)) true

theorem W_ret (F : Block → Block) (b : Bool) :
    W F (.ret b) = if b = true then 1 else 0 := by
  unfold W; rw [run_ret]; cases b <;> simp

theorem W_query (F : Block → Block) (x : Block) (k : Block → OracleAdv Block Block) :
    W F (.query x k) = W F (k (F x)) := by
  unfold W; rw [run_query]

theorem W_sample (F : Block → Block) (p : PMF ℕ) (k : ℕ → OracleAdv Block Block) :
    W F (.sample p k) = ∑' i, p i * W F (k i) := by
  unfold W; rw [run_sample, PMF.bind_apply]

theorem W_queryList (F : Block → Block) (xs : List Block) (k : List Block → OracleAdv Block Block) :
    W F (queryList xs k) = W F (k (xs.map F)) := by
  unfold W; rw [run_queryList]

theorem W_le_one (F : Block → Block) (B : OracleAdv Block Block) : W F B ≤ 1 := by
  unfold W; exact PMF.coe_le_one _ _

/-! ## Bookkeeping -/
theorem encRecs_append (h l : Hist) : encRecs (h ++ l) = encRecs h ++ encRecs l := by
  induction h with
  | nil => simp [encRecs]
  | cons a t ih =>
    obtain ⟨q, r⟩ := a
    rcases q with ⟨N, A, M⟩ | y
    · rcases r with ⟨C, T⟩ | o
      · simp [encRecs, ih]
      · simp [encRecs, ih]
    · simp [encRecs, ih]

theorem encRecs_inl (h : Hist) (N A M : Bits) (y : Bits × Bits) :
    encRecs (h ++ [(.inl (N, A, M), .inl y)]) = encRecs h ++ [(N, A, M, y.1, y.2)] := by
  rw [encRecs_append]
  simp [encRecs]

theorem encRecs_inr (h : Hist) (x : Bits × Bits × Bits × Bits) :
    encRecs (h ++ [(.inr x, .inr none)]) = encRecs h := by
  rw [encRecs_append]
  simp [encRecs]

/-- Number of decryption queries of a history. -/
def decs (h : Hist) : ℕ := (h.filterMap fun z => z.1.getRight?).length

theorem decs_inl (h : Hist) (x : Bits × Bits × Bits) (r : AuthReply) :
    decs (h ++ [(.inl x, r)]) = decs h := by
  simp [decs, List.filterMap_append]

theorem decs_inr (h : Hist) (x : Bits × Bits × Bits × Bits) (r : AuthReply) :
    decs (h ++ [(.inr x, r)]) = decs h + 1 := by
  simp [decs, List.filterMap_append]

theorem decs_le_of_guard (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (x : Bits × Bits × Bits × Bits)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr x)) : decs h + 1 ≤ q' := by
  have h2 := hg.2.1
  have : decs (h ++ [((Sum.inr x : AuthQuery), (Sum.inr none : AuthReply))]) ≤ q' := h2
  rw [decs_inr] at this
  exact this

/-- Every encryption record of `h` is consistent with `F`. -/
def Cons (τ : ℕ) (F : Block → Block) (h : Hist) : Prop :=
  ∀ e ∈ encRecs h, gcmEnc τ F e.1 e.2.1 e.2.2.1 = (e.2.2.2.1, e.2.2.2.2)

theorem cons_inl (τ : ℕ) (F : Block → Block) (h : Hist) (N A M : Bits) (hc : Cons τ F h) :
    Cons τ F (h ++ [(.inl (N, A, M), .inl (gcmEnc τ F N A M))]) := by
  intro e he
  rw [encRecs_inl] at he
  rcases List.mem_append.mp he with he | he
  · exact hc e he
  · rw [List.mem_singleton] at he
    subst he
    rfl

theorem cons_inr (τ : ℕ) (F : Block → Block) (h : Hist) (x : Bits × Bits × Bits × Bits)
    (hc : Cons τ F h) : Cons τ F (h ++ [(.inr x, .inr none)]) := by
  intro e he
  rw [encRecs_inr] at he
  exact hc e he

/-! ## GCM-ℰ from the queried blocks -/
theorem pts_eq (L : Block) (N : Bits) (m : ℕ) :
    pts L N m = initCounter L N :: (List.range m).map fun j => inc^[j + 1] (initCounter L N) := by
  unfold pts
  rw [List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem encReply_eq_gcmEnc (τ : ℕ) (F : Block → Block) (N A M : Bits) :
    encReply τ (F 0) (((pts (F 0) N (blockLen 128 M)).map F).headD 0)
        ((pts (F 0) N (blockLen 128 M)).map F).tail A M = gcmEnc τ F N A M := by
  rw [pts_eq]
  simp only [List.map_cons, List.headD_cons, List.tail_cons, List.map_map]
  rfl

end IOM.T2V.PartD
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartD
open IOM IOM.T2V
variable (τ q q' σ ℓN ℓA : ℕ) (L : Block)
/-! ## Equations of the simulations -/
theorem sim_ret' (b : Bool) (h : Hist) : sim τ q q' σ ℓN ℓA L (.ret b) h = .ret false := by
  rw [sim.eq_def]

theorem sim_sample' (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist) :
    sim τ q q' σ ℓN ℓA L (.sample p k) h = .sample p fun i => sim τ q q' σ ℓN ℓA L (k i) h := by
  rw [sim.eq_def]

theorem sim_noguard (x : AuthQuery) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : ¬ Guard τ q q' σ ℓN ℓA h x) : sim τ q q' σ ℓN ℓA L (.query x k) h = .ret false := by
  rw [sim.eq_def]; dsimp only; rw [if_neg hg]

theorem sim_enc (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) :
    sim τ q q' σ ℓN ℓA L (.query (.inl (N, A, M)) k) h =
      queryList (pts L N (blockLen 128 M)) fun vs =>
        sim τ q q' σ ℓN ℓA L (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
          (h ++ [(.inl (N, A, M), .inl (encReply τ L (vs.headD 0) vs.tail A M))]) := by
  rw [sim.eq_def]; dsimp only; rw [if_pos hg]

theorem sim_dec (N A C T : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    sim τ q q' σ ℓN ℓA L (.query (.inr (N, A, C, T)) k) h =
      .query (initCounter L N) fun e0 =>
        if decValid τ L e0 N A C T then .ret true
        else sim τ q q' σ ℓN ℓA L (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) := by
  rw [sim.eq_def]; dsimp only; rw [if_pos hg]

theorem simBad_sample (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist) :
    simBad τ q q' σ ℓN ℓA L (.sample p k) h =
      .sample p fun i => simBad τ q q' σ ℓN ℓA L (k i) h := by
  rw [simBad.eq_def]

theorem simBad_coll (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) (hc : encColl L h N M) :
    simBad τ q q' σ ℓN ℓA L (.query (.inl (N, A, M)) k) h = .ret true := by
  rw [simBad.eq_def]; dsimp only; rw [if_pos hg, if_pos hc]

theorem simBad_enc (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) (hc : ¬ encColl L h N M) :
    simBad τ q q' σ ℓN ℓA L (.query (.inl (N, A, M)) k) h =
      queryList (pts L N (blockLen 128 M)) fun vs =>
        simBad τ q q' σ ℓN ℓA L (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
          (h ++ [(.inl (N, A, M), .inl (encReply τ L (vs.headD 0) vs.tail A M))]) := by
  rw [simBad.eq_def]; dsimp only; rw [if_pos hg, if_neg hc]

theorem simBad_dec (N A C T : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    simBad τ q q' σ ℓN ℓA L (.query (.inr (N, A, C, T)) k) h =
      simBad τ q q' σ ℓN ℓA L (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) := by
  rw [simBad.eq_def]; dsimp only; rw [if_pos hg]

theorem simK_sample (n : ℕ) (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist) :
    simK τ q q' σ ℓN ℓA L n (.sample p k) h =
      .sample p fun i => simK τ q q' σ ℓN ℓA L n (k i) h := by
  rw [simK.eq_def]

theorem simK_enc (n : ℕ) (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) (hc : ¬ encColl L h N M) :
    simK τ q q' σ ℓN ℓA L n (.query (.inl (N, A, M)) k) h =
      queryList (pts L N (blockLen 128 M)) fun vs =>
        simK τ q q' σ ℓN ℓA L n (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
          (h ++ [(.inl (N, A, M), .inl (encReply τ L (vs.headD 0) vs.tail A M))]) := by
  rw [simK.eq_def]; dsimp only; rw [if_pos hg, if_neg hc]

theorem simK_dec_zero (N A C T : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    simK τ q q' σ ℓN ℓA L 0 (.query (.inr (N, A, C, T)) k) h = decTest τ L h N A C T := by
  rw [simK.eq_def]; dsimp only; rw [if_pos hg]

theorem simK_dec_succ (n : ℕ) (N A C T : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    simK τ q q' σ ℓN ℓA L (n + 1) (.query (.inr (N, A, C, T)) k) h =
      simK τ q q' σ ℓN ℓA L n (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) := by
  rw [simK.eq_def]; dsimp only; rw [if_pos hg]

end IOM.T2V.PartD
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartD
open IOM IOM.T2V
/-! ## `decTest` accepts whenever the real decryption does -/
theorem q1_of_valid (τ : ℕ) (F : Block → Block) (N A C T : Bits)
    (e : Bits × Bits × Bits × Bits × Bits) (he1 : e.1 = N)
    (hc : gcmEnc τ F e.1 e.2.1 e.2.2.1 = (e.2.2.2.1, e.2.2.2.2))
    (hv : decValid τ (F 0) (F (initCounter (F 0) N)) N A C T = true) :
    q1Valid τ (F 0) N A C T e = true := by
  obtain ⟨N', eA, eM, eC, eT⟩ := e
  simp only at he1 hc ⊢
  subst he1
  unfold gcmEnc at hc
  simp only [Prod.mk.injEq] at hc
  obtain ⟨h1, h2⟩ := hc
  rw [h1] at h2
  unfold decValid at hv
  unfold q1Valid
  rw [decide_eq_true_eq] at hv ⊢
  refine ⟨hv.1, ?_⟩
  rw [hv.2, ← h2, ← msb_xor]
  congr 2
  rw [BitVec.xor_assoc, ← BitVec.xor_assoc (ghash (F 0) eA eC), BitVec.xor_self, BitVec.zero_xor]

theorem decTest_one (τ : ℕ) (F : Block → Block) (h : Hist) (N A C T : Bits) (hc : Cons τ F h)
    (hv : decValid τ (F 0) (F (initCounter (F 0) N)) N A C T = true) :
    W F (decTest τ (F 0) h N A C T) = 1 := by
  have hd : decDom N A C := by
    unfold decValid at hv; exact (of_decide_eq_true hv).1
  unfold decTest
  rw [if_pos hd]
  rcases he : encLookup h N with _ | e
  · dsimp only
    split_ifs with hu
    · rw [W_ret]; simp
    · rw [W_query, W_ret, hv]; simp
  · dsimp only
    rw [W_ret]
    unfold encLookup at he
    have hmem := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    have he1 : e.1 = N := of_decide_eq_true hp
    rw [q1_of_valid τ F N A C T e he1 (hc e hmem) hv]
    simp

end IOM.T2V.PartD
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartD
open IOM IOM.T2V
variable (τ q q' σ ℓN ℓA : ℕ) (F : Block → Block)
/-! ## The three simulations against a fixed `F` -/
theorem Ws_enc (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) :
    W F (sim τ q q' σ ℓN ℓA (F 0) (.query (.inl (N, A, M)) k) h) =
      W F (sim τ q q' σ ℓN ℓA (F 0) (k (.inl (gcmEnc τ F N A M)))
        (h ++ [(.inl (N, A, M), .inl (gcmEnc τ F N A M))])) := by
  rw [sim_enc τ q q' σ ℓN ℓA (F 0) N A M k h hg]
  simp only [W_queryList, encReply_eq_gcmEnc]

theorem Wb_enc (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) (hc : ¬ encColl (F 0) h N M) :
    W F (simBad τ q q' σ ℓN ℓA (F 0) (.query (.inl (N, A, M)) k) h) =
      W F (simBad τ q q' σ ℓN ℓA (F 0) (k (.inl (gcmEnc τ F N A M)))
        (h ++ [(.inl (N, A, M), .inl (gcmEnc τ F N A M))])) := by
  rw [simBad_enc τ q q' σ ℓN ℓA (F 0) N A M k h hg hc]
  simp only [W_queryList, encReply_eq_gcmEnc]

theorem Wk_enc (n : ℕ) (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) (hc : ¬ encColl (F 0) h N M) :
    W F (simK τ q q' σ ℓN ℓA (F 0) n (.query (.inl (N, A, M)) k) h) =
      W F (simK τ q q' σ ℓN ℓA (F 0) n (k (.inl (gcmEnc τ F N A M)))
        (h ++ [(.inl (N, A, M), .inl (gcmEnc τ F N A M))])) := by
  rw [simK_enc τ q q' σ ℓN ℓA (F 0) n N A M k h hg hc]
  simp only [W_queryList, encReply_eq_gcmEnc]

theorem Ws_dec (N A C T : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    W F (sim τ q q' σ ℓN ℓA (F 0) (.query (.inr (N, A, C, T)) k) h) =
      if decValid τ (F 0) (F (initCounter (F 0) N)) N A C T = true then 1 else
        W F (sim τ q q' σ ℓN ℓA (F 0) (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)])) := by
  rw [sim_dec τ q q' σ ℓN ℓA (F 0) N A C T k h hg, W_query]
  split_ifs with h1
  · rw [W_ret]; simp
  · rfl

end IOM.T2V.PartD
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartD
open IOM IOM.T2V
/-- Pointwise in `F`: B ⇒ 1 only through a collision or an accepted decryption test. -/
theorem main (τ q q' σ ℓN ℓA : ℕ) (F : Block → Block) (A : AuthAdv) :
    ∀ h : Hist, Cons τ F h →
      W F (sim τ q q' σ ℓN ℓA (F 0) A h) ≤
        W F (simBad τ q q' σ ℓN ℓA (F 0) A h) +
          ∑ n ∈ Finset.range (q' - decs h), W F (simK τ q q' σ ℓN ℓA (F 0) n A h) := by
  induction A with
  | ret b =>
    intro h _
    rw [sim_ret', W_ret]
    simp
  | sample p k ih =>
    intro h hc
    rw [sim_sample', simBad_sample, W_sample, W_sample,
      Finset.sum_congr rfl (fun n _ => by rw [simK_sample, W_sample])]
    calc ∑' i, p i * W F (sim τ q q' σ ℓN ℓA (F 0) (k i) h)
        ≤ ∑' i, p i * (W F (simBad τ q q' σ ℓN ℓA (F 0) (k i) h) +
            ∑ n ∈ Finset.range (q' - decs h), W F (simK τ q q' σ ℓN ℓA (F 0) n (k i) h)) :=
          ENNReal.tsum_le_tsum fun i => mul_le_mul' le_rfl (ih i h hc)
      _ = ∑' i, p i * W F (simBad τ q q' σ ℓN ℓA (F 0) (k i) h) +
            ∑ n ∈ Finset.range (q' - decs h),
              ∑' i, p i * W F (simK τ q q' σ ℓN ℓA (F 0) n (k i) h) := by
          simp_rw [mul_add, Finset.mul_sum]
          rw [ENNReal.tsum_add, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  | query x k ih =>
    intro h hc
    by_cases hg : Guard τ q q' σ ℓN ℓA h x
    swap
    · rw [sim_noguard τ q q' σ ℓN ℓA (F 0) x k h hg, W_ret]
      simp
    rcases x with ⟨N, A, M⟩ | ⟨N, A, C, T⟩
    · by_cases hcol : encColl (F 0) h N M
      · rw [simBad_coll τ q q' σ ℓN ℓA (F 0) N A M k h hg hcol, W_ret]
        simp only [if_true]
        exact (W_le_one F _).trans le_self_add
      · rw [Ws_enc τ q q' σ ℓN ℓA F N A M k h hg, Wb_enc τ q q' σ ℓN ℓA F N A M k h hg hcol,
          Finset.sum_congr rfl (fun n _ => Wk_enc τ q q' σ ℓN ℓA F n N A M k h hg hcol)]
        have := ih (.inl (gcmEnc τ F N A M)) _ (cons_inl τ F h N A M hc)
        rw [decs_inl] at this
        exact this
    · have hq := decs_le_of_guard τ q q' σ ℓN ℓA h (N, A, C, T) hg
      have ih' := ih (.inr none) _ (cons_inr τ F h (N, A, C, T) hc)
      rw [decs_inr] at ih'
      have e : q' - decs h = (q' - (decs h + 1)) + 1 := by omega
      rw [Ws_dec τ q q' σ ℓN ℓA F N A C T k h hg, simBad_dec τ q q' σ ℓN ℓA (F 0) N A C T k h hg,
        e, Finset.sum_range_succ',
        Finset.sum_congr rfl (fun n _ => by rw [simK_dec_succ τ q q' σ ℓN ℓA (F 0) n N A C T k h hg]),
        simK_dec_zero τ q q' σ ℓN ℓA (F 0) N A C T k h hg]
      split_ifs with hv
      · rw [decTest_one τ F h N A C T hc hv]
        exact le_add_left (le_add_left le_rfl)
      · exact ih'.trans (add_le_add le_rfl le_self_add)

/-! ## Averaging over the random function -/
theorem rfRun_apply (B : OracleAdv Block Block) :
    rfRun B true = ∑' F, randFunc F * W F B := by
  unfold rfRun W
  rw [PMF.bind_apply]

theorem cons_nil (τ : ℕ) (F : Block → Block) : Cons τ F [] := by
  intro e he
  simp [encRecs] at he

theorem rf_decomp_ennreal (τ : ℕ) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv) :
    rfRun (simAdv τ q q' σ ℓN ℓA A) true ≤
      rfRun (badAdv τ q q' σ ℓN ℓA A) true +
        ∑ k ∈ Finset.range q', rfRun (testAdv τ q q' σ ℓN ℓA k A) true := by
  rw [rfRun_apply, rfRun_apply, Finset.sum_congr rfl (fun k _ => rfRun_apply _)]
  unfold simAdv badAdv testAdv
  simp only [W_query]
  calc ∑' F, randFunc F * W F (sim τ q q' σ ℓN ℓA (F 0) A [])
      ≤ ∑' F, randFunc F * (W F (simBad τ q q' σ ℓN ℓA (F 0) A []) +
          ∑ k ∈ Finset.range q', W F (simK τ q q' σ ℓN ℓA (F 0) k A [])) := by
        refine ENNReal.tsum_le_tsum fun F => mul_le_mul' le_rfl ?_
        have := main τ q q' σ ℓN ℓA F A [] (cons_nil τ F)
        simpa [decs] using this
    _ = ∑' F, randFunc F * W F (simBad τ q q' σ ℓN ℓA (F 0) A []) +
          ∑ k ∈ Finset.range q', ∑' F, randFunc F * W F (simK τ q q' σ ℓN ℓA (F 0) k A []) := by
        simp_rw [mul_add, Finset.mul_sum]
        rw [ENNReal.tsum_add, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]

/-- B ⇒ 1 only through a collision or an accepted `k`-th decryption query. -/
theorem rf_decomp (τ : ℕ) (hτ : τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv) :
    prOne (rfRun (simAdv τ q q' σ ℓN ℓA A)) ≤
      prOne (rfRun (badAdv τ q q' σ ℓN ℓA A)) +
        ∑ k ∈ Finset.range q', prOne (rfRun (testAdv τ q q' σ ℓN ℓA k A)) := by
  unfold prOne
  have hfin : ∀ k ∈ Finset.range q', rfRun (testAdv τ q q' σ ℓN ℓA k A) true ≠ ⊤ :=
    fun k _ => PMF.apply_ne_top _ _
  rw [← ENNReal.toReal_sum hfin, ← ENNReal.toReal_add (PMF.apply_ne_top _ _)
    (ENNReal.sum_ne_top.mpr hfin)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.sum_ne_top.mpr hfin⟩)
    (rf_decomp_ennreal τ q q' σ ℓN ℓA A)

end IOM.T2V.PartD
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
/-! ## PartD: the random-function world, decomposed -/
alias rf_decomp := IOM.T2V.PartD.rf_decomp

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartN
open IOM IOM.T2V
/-! ## Running an adversary -/
theorem run_ret (O : Block → PMF Block) (b : Bool) :
    (OracleAdv.ret b : OracleAdv Block Block).run O = PMF.pure b := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.pure_map]

theorem run_query (O : Block → PMF Block) (x : Block) (k : Block → OracleAdv Block Block) :
    (OracleAdv.query x k).run O = (O x).bind fun r => (k r).run O := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.map_bind, PMF.bind_map, Function.comp_def]

theorem run_sample (O : Block → PMF Block) (p : PMF ℕ) (k : ℕ → OracleAdv Block Block) :
    (OracleAdv.sample p k).run O = p.bind fun i => (k i).run O := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.map_bind]

/-! ## Uniform weights are constant -/
theorem randFunc_const (F F' : Block → Block) : randFunc F = randFunc F' := by
  unfold randFunc
  rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]

theorem randBlock_const (y y' : Block) : randBlock y = randBlock y' := by
  unfold randBlock
  rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]

/-! ## Two involutions -/
theorem xor_xor_cancel (a z : Block) : a ^^^ (a ^^^ z) = z := by
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem xor_xor_cancel' (a z : Block) : (a ^^^ z) ^^^ z = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- `z ↦ a ⊕ z`. -/
def xorEquiv (a : Block) : Block ≃ Block where
  toFun z := a ^^^ z
  invFun z := a ^^^ z
  left_inv z := xor_xor_cancel a z
  right_inv z := xor_xor_cancel a z

/-- `F ↦ F[x ↦ F x ⊕ z]`. -/
def shiftEquiv (x z : Block) : (Block → Block) ≃ (Block → Block) where
  toFun F := Function.update F x (F x ^^^ z)
  invFun F := Function.update F x (F x ^^^ z)
  left_inv F := by
    simp only [Function.update_self, Function.update_idem, xor_xor_cancel', Function.update_eq_self]
  right_inv F := by
    simp only [Function.update_self, Function.update_idem, xor_xor_cancel', Function.update_eq_self]

/-- Averaging: the value `F x` of a uniform random function is a uniform block independent of the
other values. -/
theorem avg (x : Block) (G : Block → (Block → Block) → ENNReal)
    (hG : ∀ y F w, G y (Function.update F x w) = G y F) :
    ∑' F, randFunc F * G (F x) F = ∑' y, randBlock y * ∑' F, randFunc F * G y F := by
  have step1 : ∀ z, ∑' F, randFunc F * G (F x) F = ∑' F, randFunc F * G (F x ^^^ z) F := by
    intro z
    rw [← (shiftEquiv x z).tsum_eq (fun F => randFunc F * G (F x ^^^ z) F)]
    refine tsum_congr fun F => ?_
    show randFunc F * G (F x) F =
      randFunc (Function.update F x (F x ^^^ z)) *
        G (Function.update F x (F x ^^^ z) x ^^^ z) (Function.update F x (F x ^^^ z))
    rw [Function.update_self, xor_xor_cancel', hG, randFunc_const (Function.update _ _ _) F]
  calc ∑' F, randFunc F * G (F x) F
      = ∑' z, randBlock z * ∑' F, randFunc F * G (F x) F := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ = ∑' z, randBlock z * ∑' F, randFunc F * G (F x ^^^ z) F :=
        tsum_congr fun z => by rw [step1 z]
    _ = ∑' z, ∑' F, randFunc F * (randBlock z * G (F x ^^^ z) F) := by
        refine tsum_congr fun z => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun F => ?_
        ring
    _ = ∑' F, ∑' z, randFunc F * (randBlock z * G (F x ^^^ z) F) := ENNReal.tsum_comm
    _ = ∑' F, randFunc F * ∑' y, randBlock y * G y F := by
        refine tsum_congr fun F => ?_
        rw [ENNReal.tsum_mul_left]
        refine congrArg (randFunc F * ·) ?_
        rw [← (xorEquiv (F x)).tsum_eq (fun y => randBlock y * G y F)]
        refine tsum_congr fun z => ?_
        show randBlock z * G (F x ^^^ z) F = randBlock (F x ^^^ z) * G (F x ^^^ z) F
        rw [randBlock_const z]
    _ = ∑' F, ∑' y, randBlock y * (randFunc F * G y F) := by
        refine tsum_congr fun F => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        ring
    _ = ∑' y, ∑' F, randBlock y * (randFunc F * G y F) := ENNReal.tsum_comm
    _ = ∑' y, randBlock y * ∑' F, randFunc F * G y F :=
        tsum_congr fun y => ENNReal.tsum_mul_left

/-! ## Overriding a function by a history -/
/-- `F` overridden by the pairs of `h` (the earliest pair wins). -/
def ov : List (Block × Block) → (Block → Block) → Block → Block
  | [], F => F
  | p :: t, F => Function.update (ov t F) p.1 p.2

theorem ov_append_single (h : List (Block × Block)) (x y : Block) (F : Block → Block) :
    ov (h ++ [(x, y)]) F = ov h (Function.update F x y) := by
  induction h with
  | nil => rfl
  | cons p t ih => simp only [List.cons_append, ov, ih]

theorem ov_apply_of_not_mem (h : List (Block × Block)) (x : Block) (F : Block → Block)
    (hx : x ∉ h.map Prod.fst) : ov h F x = F x := by
  induction h with
  | nil => rfl
  | cons p t ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    simp only [ov]
    rw [Function.update_of_ne hx.1, ih hx.2]

/-- The no-repeat predicate holds of the current history. -/
theorem nodup_of_allPaths (B : OracleAdv Block Block) :
    ∀ h : List (Block × Block),
      B.AllPaths (fun _ _ => True) (fun h => (h.map Prod.fst).Nodup) h → (h.map Prod.fst).Nodup := by
  induction B with
  | ret b => intro h H; exact H
  | query x k ih =>
    intro h H
    have := ih 0 _ (H 0 trivial)
    rw [List.map_append] at this
    exact this.of_append_left
  | sample p k ih =>
    intro h H
    obtain ⟨i, hi⟩ := p.support_nonempty
    exact ih i h (H i hi)

theorem not_mem_of_allPaths (x : Block) (k : Block → OracleAdv Block Block) (h : List (Block × Block))
    (H : (OracleAdv.query x k).AllPaths (fun _ _ => True) (fun h => (h.map Prod.fst).Nodup) h) :
    x ∉ h.map Prod.fst := by
  have := nodup_of_allPaths _ _ (H 0 trivial)
  rw [List.map_append, List.map_singleton, List.nodup_append] at this
  intro hx
  have h2 := this.2.2
  simp only [List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  simp only [List.mem_singleton] at h2
  exact h2 p.1 (List.mem_map_of_mem hp) p.1 rfl rfl

theorem key (B : OracleAdv Block Block) :
    ∀ h : List (Block × Block),
      B.AllPaths (fun _ _ => True) (fun h => (h.map Prod.fst).Nodup) h → ∀ b,
        ∑' F, randFunc F * (B.run fun z => PMF.pure (ov h F z)) b = (B.run fun _ => randBlock) b := by
  induction B with
  | ret c =>
    intro h _ b
    simp only [run_ret]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query x k ih =>
    intro h H b
    have hx := not_mem_of_allPaths x k h H
    simp only [run_query]
    rw [PMF.bind_apply]
    simp only [PMF.pure_bind]
    have e1 : ∀ F, ov h F x = F x := fun F => ov_apply_of_not_mem h x F hx
    calc ∑' F, randFunc F * ((k (ov h F x)).run fun z => PMF.pure (ov h F z)) b
        = ∑' F, randFunc F * (fun y F' => ((k y).run fun z =>
            PMF.pure (ov h (Function.update F' x y) z)) b) (F x) F := by
          refine tsum_congr fun F => ?_
          simp only [e1, Function.update_eq_self]
      _ = ∑' y, randBlock y * ∑' F, randFunc F * ((k y).run fun z =>
            PMF.pure (ov h (Function.update F x y) z)) b := by
          have hG : ∀ (y : Block) (F' : Block → Block) (w : Block),
              ((k y).run fun z => PMF.pure (ov h (Function.update (Function.update F' x w) x y) z)) b =
                ((k y).run fun z => PMF.pure (ov h (Function.update F' x y) z)) b := by
            intro y F' w
            simp only [Function.update_idem]
          exact avg x (fun y F' => ((k y).run fun z =>
            PMF.pure (ov h (Function.update F' x y) z)) b) hG
      _ = ∑' y, randBlock y * ((k y).run fun _ => randBlock) b := by
          refine tsum_congr fun y => ?_
          rw [← ih y (h ++ [(x, y)]) (H y trivial) b]
          simp only [ov_append_single]
  | sample p k ih =>
    intro h H b
    simp only [run_sample]
    simp only [PMF.bind_apply]
    calc ∑' F, randFunc F * ∑' i, p i * ((k i).run fun z => PMF.pure (ov h F z)) b
        = ∑' F, ∑' i, p i * (randFunc F * ((k i).run fun z => PMF.pure (ov h F z)) b) := by
          refine tsum_congr fun F => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun i => ?_
          ring
      _ = ∑' i, ∑' F, p i * (randFunc F * ((k i).run fun z => PMF.pure (ov h F z)) b) :=
          ENNReal.tsum_comm
      _ = ∑' i, p i * ((k i).run fun _ => randBlock) b := by
          refine tsum_congr fun i => ?_
          rw [ENNReal.tsum_mul_left]
          by_cases hp : p i = 0
          · simp [hp]
          · rw [ih i h (H i ((PMF.mem_support_iff p i).mpr hp)) b]

/-- A random function answers a non-repeating adversary like the fresh oracle. -/
theorem rfRun_eq_freshRun (B : OracleAdv Block Block) (hB : NoRepeat B) :
    rfRun B = freshRun B := by
  ext b
  unfold rfRun freshRun
  rw [PMF.bind_apply]
  exact key B [] hB b

end IOM.T2V.PartN
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
/-! ## PartN: no repeats -/
alias rfRun_eq_freshRun := IOM.T2V.PartN.rfRun_eq_freshRun

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartN
open IOM IOM.T2V
/-! ## No repeats: bookkeeping -/
theorem encRecs_append (h l : Hist) : encRecs (h ++ l) = encRecs h ++ encRecs l := by
  induction h with
  | nil => simp [encRecs]
  | cons a t ih =>
    obtain ⟨q, r⟩ := a
    rcases q with ⟨N, A, M⟩ | y
    · rcases r with ⟨C, T⟩ | o
      · simp [encRecs, ih]
      · simp [encRecs, ih]
    · simp [encRecs, ih]

theorem encRecs_inl (h : Hist) (N A M : Bits) (y : Bits × Bits) :
    encRecs (h ++ [(.inl (N, A, M), .inl y)]) = encRecs h ++ [(N, A, M, y.1, y.2)] := by
  rw [encRecs_append]
  simp [encRecs]

theorem encRecs_inr (h : Hist) (x : Bits × Bits × Bits × Bits) :
    encRecs (h ++ [(.inr x, .inr none)]) = encRecs h := by
  rw [encRecs_append]
  simp [encRecs]

theorem usedPts_inl (L : Block) (h : Hist) (N A M : Bits) (y : Bits × Bits) :
    usedPts L (h ++ [(.inl (N, A, M), .inl y)]) = usedPts L h ++ pts L N (blockLen 128 M) := by
  unfold usedPts
  rw [encRecs_inl, List.flatMap_append]
  simp

theorem usedPts_inr (L : Block) (h : Hist) (x : Bits × Bits × Bits × Bits) :
    usedPts L (h ++ [(.inr x, .inr none)]) = usedPts L h := by
  unfold usedPts
  rw [encRecs_inr]

theorem blockLen_le_of_guard (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (N A M : Bits)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) : blockLen 128 M ≤ 2 ^ 32 - 2 := by
  have hv := hg.2.2.2.2.2.2.1
  have hm : (N, A, M) ∈ (h ++ [((Sum.inl (N, A, M) : AuthQuery), (Sum.inr none : AuthReply))]).filterMap
      fun z => z.1.getLeft? := by
    simp [List.mem_filterMap]
  have hM : M.length ≤ 128 * (2 ^ 32 - 2) := (hv _ hm).2.2
  unfold blockLen
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
  have : M.length ≤ (2 ^ 32 - 2) * 128 := by rw [Nat.mul_comm]; exact hM
  exact_mod_cast this

/-- The invariant: the block queries so far are exactly `usedPts L h`, without repeats. -/
def Inv (L : Block) (h : Hist) (bh : List (Block × Block)) : Prop :=
  bh.map Prod.fst = usedPts L h ∧ (usedPts L h).Nodup

theorem inv_nil (L : Block) : Inv L [] [(0, L)] := by
  refine ⟨?_, ?_⟩
  · simp [usedPts, encRecs]
  · simp [usedPts, encRecs]

theorem inv_nodup (L : Block) (h : Hist) (bh : List (Block × Block)) (hI : Inv L h bh) :
    (bh.map Prod.fst).Nodup := by
  rw [hI.1]; exact hI.2

theorem inv_enc (τ q q' σ ℓN ℓA : ℕ) (L : Block) (h : Hist) (bh : List (Block × Block))
    (N A M : Bits) (y : Bits × Bits) (hI : Inv L h bh)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) (hc : ¬ encColl L h N M)
    (ys : List Block) (hys : ys.length = (pts L N (blockLen 128 M)).length) :
    Inv L (h ++ [(.inl (N, A, M), .inl y)]) (bh ++ (pts L N (blockLen 128 M)).zip ys) := by
  rw [Inv, usedPts_inl, List.map_append, List.map_fst_zip (le_of_eq hys.symm), hI.1]
  refine ⟨rfl, ?_⟩
  rw [List.nodup_append]
  refine ⟨hI.2, pts_nodup L N _ (blockLen_le_of_guard τ q q' σ ℓN ℓA h N A M hg), ?_⟩
  intro a ha b hb hab
  subst hab
  exact hc ⟨a, hb, ha⟩

theorem inv_dec (L : Block) (h : Hist) (bh : List (Block × Block)) (x : Bits × Bits × Bits × Bits)
    (hI : Inv L h bh) : Inv L (h ++ [(.inr x, .inr none)]) bh := by
  rw [Inv, usedPts_inr]; exact hI

theorem allPaths_queryList (P : List (Block × Block) → Prop) (xs : List Block)
    (k : List Block → OracleAdv Block Block) :
    ∀ bh : List (Block × Block),
      (∀ ys : List Block, ys.length = xs.length →
        (k ys).AllPaths (fun _ _ => True) P (bh ++ xs.zip ys)) →
      (queryList xs k).AllPaths (fun _ _ => True) P bh := by
  induction xs generalizing k with
  | nil =>
    intro bh H
    have := H [] rfl
    simpa [queryList] using this
  | cons x xs ih =>
    intro bh H r _
    refine ih (fun ys => k (r :: ys)) (bh ++ [(x, r)]) ?_
    intro ys hys
    have := H (r :: ys) (by simp [hys])
    simpa [List.append_assoc] using this

end IOM.T2V.PartN
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartN
open IOM IOM.T2V
variable (τ q q' σ ℓN ℓA : ℕ) (L : Block)
/-! ## Equations of the simulations -/
theorem simBad_ret (b : Bool) (h : Hist) : simBad τ q q' σ ℓN ℓA L (.ret b) h = .ret false := by
  rw [simBad.eq_def]

theorem simBad_sample (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist) :
    simBad τ q q' σ ℓN ℓA L (.sample p k) h =
      .sample p fun i => simBad τ q q' σ ℓN ℓA L (k i) h := by
  rw [simBad.eq_def]

theorem simBad_noguard (x : AuthQuery) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : ¬ Guard τ q q' σ ℓN ℓA h x) : simBad τ q q' σ ℓN ℓA L (.query x k) h = .ret false := by
  rw [simBad.eq_def]; dsimp only; rw [if_neg hg]

theorem simBad_coll (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) (hc : encColl L h N M) :
    simBad τ q q' σ ℓN ℓA L (.query (.inl (N, A, M)) k) h = .ret true := by
  rw [simBad.eq_def]; dsimp only; rw [if_pos hg, if_pos hc]

theorem simBad_enc (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) (hc : ¬ encColl L h N M) :
    simBad τ q q' σ ℓN ℓA L (.query (.inl (N, A, M)) k) h =
      queryList (pts L N (blockLen 128 M)) fun vs =>
        simBad τ q q' σ ℓN ℓA L (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
          (h ++ [(.inl (N, A, M), .inl (encReply τ L (vs.headD 0) vs.tail A M))]) := by
  rw [simBad.eq_def]; dsimp only; rw [if_pos hg, if_neg hc]

theorem simBad_dec (N A C T : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    simBad τ q q' σ ℓN ℓA L (.query (.inr (N, A, C, T)) k) h =
      simBad τ q q' σ ℓN ℓA L (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) := by
  rw [simBad.eq_def]; dsimp only; rw [if_pos hg]

theorem simK_ret (n : ℕ) (b : Bool) (h : Hist) : simK τ q q' σ ℓN ℓA L n (.ret b) h = .ret false := by
  rw [simK.eq_def]

theorem simK_sample (n : ℕ) (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist) :
    simK τ q q' σ ℓN ℓA L n (.sample p k) h =
      .sample p fun i => simK τ q q' σ ℓN ℓA L n (k i) h := by
  rw [simK.eq_def]

theorem simK_noguard (n : ℕ) (x : AuthQuery) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : ¬ Guard τ q q' σ ℓN ℓA h x) : simK τ q q' σ ℓN ℓA L n (.query x k) h = .ret false := by
  rw [simK.eq_def]; dsimp only; rw [if_neg hg]

theorem simK_coll (n : ℕ) (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) (hc : encColl L h N M) :
    simK τ q q' σ ℓN ℓA L n (.query (.inl (N, A, M)) k) h = .ret false := by
  rw [simK.eq_def]; dsimp only; rw [if_pos hg, if_pos hc]

theorem simK_enc (n : ℕ) (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) (hc : ¬ encColl L h N M) :
    simK τ q q' σ ℓN ℓA L n (.query (.inl (N, A, M)) k) h =
      queryList (pts L N (blockLen 128 M)) fun vs =>
        simK τ q q' σ ℓN ℓA L n (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
          (h ++ [(.inl (N, A, M), .inl (encReply τ L (vs.headD 0) vs.tail A M))]) := by
  rw [simK.eq_def]; dsimp only; rw [if_pos hg, if_neg hc]

theorem simK_dec_zero (N A C T : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    simK τ q q' σ ℓN ℓA L 0 (.query (.inr (N, A, C, T)) k) h = decTest τ L h N A C T := by
  rw [simK.eq_def]; dsimp only; rw [if_pos hg]

theorem simK_dec_succ (n : ℕ) (N A C T : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    simK τ q q' σ ℓN ℓA L (n + 1) (.query (.inr (N, A, C, T)) k) h =
      simK τ q q' σ ℓN ℓA L n (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) := by
  rw [simK.eq_def]; dsimp only; rw [if_pos hg]

end IOM.T2V.PartN
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartN
open IOM IOM.T2V
/-! ## No repeats -/
theorem simBad_np (τ q q' σ ℓN ℓA : ℕ) (L : Block) (A : AuthAdv) :
    ∀ (h : Hist) (bh : List (Block × Block)), Inv L h bh →
      (simBad τ q q' σ ℓN ℓA L A h).AllPaths (fun _ _ => True)
        (fun h => (h.map Prod.fst).Nodup) bh := by
  induction A with
  | ret b =>
    intro h bh hI
    rw [simBad_ret]
    exact inv_nodup L h bh hI
  | sample p k ih =>
    intro h bh hI
    rw [simBad_sample]
    intro i _
    exact ih i h bh hI
  | query x k ih =>
    intro h bh hI
    by_cases hg : Guard τ q q' σ ℓN ℓA h x
    · rcases x with ⟨N, A, M⟩ | ⟨N, A, C, T⟩
      · by_cases hc : encColl L h N M
        · rw [simBad_coll τ q q' σ ℓN ℓA L N A M k h hg hc]
          exact inv_nodup L h bh hI
        · rw [simBad_enc τ q q' σ ℓN ℓA L N A M k h hg hc]
          refine allPaths_queryList _ _ _ bh ?_
          intro ys hys
          exact ih _ _ _ (inv_enc τ q q' σ ℓN ℓA L h bh N A M _ hI hg hc ys hys)
      · rw [simBad_dec τ q q' σ ℓN ℓA L N A C T k h hg]
        exact ih _ _ _ (inv_dec L h bh _ hI)
    · rw [simBad_noguard τ q q' σ ℓN ℓA L x k h hg]
      exact inv_nodup L h bh hI

theorem badAdv_noRepeat (τ q q' σ ℓN ℓA : ℕ) (A : AuthAdv) :
    NoRepeat (badAdv τ q q' σ ℓN ℓA A) := by
  unfold NoRepeat badAdv
  intro L _
  exact simBad_np τ q q' σ ℓN ℓA L A [] [(0, L)] (inv_nil L)

end IOM.T2V.PartN
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
alias badAdv_noRepeat := IOM.T2V.PartN.badAdv_noRepeat

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartN
open IOM IOM.T2V
theorem decTest_np (τ : ℕ) (L : Block) (h : Hist) (bh : List (Block × Block)) (N A C T : Bits)
    (hI : Inv L h bh) :
    (decTest τ L h N A C T).AllPaths (fun _ _ => True) (fun h => (h.map Prod.fst).Nodup) bh := by
  unfold decTest
  by_cases hd : decDom N A C
  · rw [if_pos hd]
    split
    · exact inv_nodup L h bh hI
    · by_cases hu : initCounter L N ∈ usedPts L h
      · rw [if_pos hu]
        exact inv_nodup L h bh hI
      · rw [if_neg hu]
        intro r _
        show ((bh ++ [(initCounter L N, r)]).map Prod.fst).Nodup
        rw [List.map_append, hI.1, List.nodup_append]
        refine ⟨hI.2, List.nodup_singleton _, ?_⟩
        intro a ha b hb hab
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb
        exact hu (hab ▸ ha)
  · rw [if_neg hd]
    exact inv_nodup L h bh hI

theorem simK_np (τ q q' σ ℓN ℓA : ℕ) (L : Block) (A : AuthAdv) :
    ∀ (n : ℕ) (h : Hist) (bh : List (Block × Block)), Inv L h bh →
      (simK τ q q' σ ℓN ℓA L n A h).AllPaths (fun _ _ => True)
        (fun h => (h.map Prod.fst).Nodup) bh := by
  induction A with
  | ret b =>
    intro n h bh hI
    rw [simK_ret]
    exact inv_nodup L h bh hI
  | sample p k ih =>
    intro n h bh hI
    rw [simK_sample]
    intro i _
    exact ih i n h bh hI
  | query x k ih =>
    intro n h bh hI
    by_cases hg : Guard τ q q' σ ℓN ℓA h x
    · rcases x with ⟨N, A, M⟩ | ⟨N, A, C, T⟩
      · by_cases hc : encColl L h N M
        · rw [simK_coll τ q q' σ ℓN ℓA L n N A M k h hg hc]
          exact inv_nodup L h bh hI
        · rw [simK_enc τ q q' σ ℓN ℓA L n N A M k h hg hc]
          refine allPaths_queryList _ _ _ bh ?_
          intro ys hys
          exact ih _ _ _ _ (inv_enc τ q q' σ ℓN ℓA L h bh N A M _ hI hg hc ys hys)
      · cases n with
        | zero =>
          rw [simK_dec_zero τ q q' σ ℓN ℓA L N A C T k h hg]
          exact decTest_np τ L h bh N A C T hI
        | succ n =>
          rw [simK_dec_succ τ q q' σ ℓN ℓA L n N A C T k h hg]
          exact ih _ _ _ _ (inv_dec L h bh _ hI)
    · rw [simK_noguard τ q q' σ ℓN ℓA L n x k h hg]
      exact inv_nodup L h bh hI

theorem testAdv_noRepeat (τ q q' σ ℓN ℓA : ℕ) (k : ℕ) (A : AuthAdv) :
    NoRepeat (testAdv τ q q' σ ℓN ℓA k A) := by
  unfold NoRepeat testAdv
  intro L _
  exact simK_np τ q q' σ ℓN ℓA L A k [] [(0, L)] (inv_nil L)

end IOM.T2V.PartN
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
alias testAdv_noRepeat := IOM.T2V.PartN.testAdv_noRepeat

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartF
open IOM IOM.T2V
/-! ## Copied from eq_26 (IOM.L2): int, str, inc -/
theorem foldl_int (l : Bits) (acc : ℕ) :
    l.foldl (fun acc b => 2 * acc + b.toNat) acc = acc * 2 ^ l.length + int l := by
  induction l generalizing acc with
  | nil => simp [int]
  | cons b t ih =>
    have h1 : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
      unfold int
      simp only [List.foldl_cons]
      rw [ih, ih]; simp
    rw [List.foldl_cons, ih, h1]; simp only [List.length_cons, pow_succ]
    have : 2 * acc * 2 ^ t.length = acc * (2 ^ t.length * 2) := by ring
    ring

theorem int_cons (b : Bool) (t : Bits) : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
  unfold int
  simp only [List.foldl_cons]
  rw [foldl_int]; simp [int]

theorem int_lt (l : Bits) : int l < 2 ^ l.length := by
  induction l with
  | nil => simp [int]
  | cons b t ih =>
    rw [int_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem int_testBit (l : Bits) : ∀ i (hi : i < l.length),
    (int l).testBit (l.length - 1 - i) = l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons b t ih =>
    intro i hi
    have hlt := int_lt t
    rw [int_cons, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    simp only [List.length_cons]
    cases i with
    | zero =>
      have : ¬ (t.length + 1 - 1 - 0 < t.length) := by omega
      rw [if_neg this]
      have : t.length + 1 - 1 - 0 - t.length = 0 := by omega
      rw [this]; cases b <;> simp
    | succ k =>
      have h1 : t.length + 1 - 1 - (k + 1) < t.length := by simp at hi; omega
      rw [if_pos h1]
      have := ih k (by simp at hi; omega)
      have e : t.length + 1 - 1 - (k + 1) = t.length - 1 - k := by omega
      have e' : t.length - (k + 1) = t.length - 1 - k := by omega
      simpa [e, e'] using this

theorem int_inj (a b : Bits) (hl : a.length = b.length) (h : int a = int b) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have e1 := int_testBit a i h1
  have e2 := int_testBit b i h2
  rw [← e1, ← e2, h, hl]

theorem length_str (ℓ a : ℕ) : (str ℓ a).length = ℓ := by simp [str]

theorem getElem_str (ℓ a i : ℕ) (hi : i < (str ℓ a).length) :
    (str ℓ a)[i] = a.testBit (ℓ - 1 - i) := by
  simp [str]

theorem int_str (ℓ a : ℕ) : int (str ℓ a) = a % 2 ^ ℓ := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < ℓ
  · have h1 : ℓ - 1 - k < (str ℓ a).length := by rw [length_str]; omega
    have := int_testBit (str ℓ a) (ℓ - 1 - k) h1
    rw [length_str, getElem_str] at this
    have e : ℓ - 1 - (ℓ - 1 - k) = k := by omega
    rw [e] at this
    rw [this]; simp [hk]
  · have := int_lt (str ℓ a)
    rw [length_str] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hk]

theorem length_toBits (x : Block) : x.toBits.length = 128 := by unfold Block.toBits; exact List.length_ofFn

theorem getElem_toBits (x : Block) (i : ℕ) (hi : i < x.toBits.length) :
    x.toBits[i] = x.getMsbD i := by
  change (List.ofFn fun i : Fin 128 => x.getMsbD i)[i]'hi = _
  exact List.getElem_ofFn ..

theorem int_toBits (x : Block) : int x.toBits = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 128
  · have h1 : 127 - k < x.toBits.length := by rw [length_toBits]; omega
    have := int_testBit x.toBits (127 - k) h1
    rw [length_toBits, getElem_toBits, BitVec.getMsbD_eq_getLsbD] at this
    have e : 128 - 1 - (127 - k) = k := by omega
    rw [e] at this
    rw [this]
    have h128 : 127 - k < 128 := by omega
    simp [h128]
    rfl
  · have := int_lt x.toBits
    rw [length_toBits] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem ofBits_toBits (x : Block) : Block.ofBits x.toBits = x := by
  unfold Block.ofBits
  rw [int_toBits]; simp

theorem toBits_ofBits (X : Bits) (hX : X.length = 128) : (Block.ofBits X).toBits = X := by
  apply int_inj _ _ (by rw [length_toBits, hX])
  rw [int_toBits]
  unfold Block.ofBits
  simp only [BitVec.toNat_ofNat]
  have := int_lt X
  rw [hX] at this
  exact Nat.mod_eq_of_lt this

theorem toBits_inj (x y : Block) (h : x.toBits = y.toBits) : x = y := by
  rw [← ofBits_toBits x, h, ofBits_toBits]

/-! ## inc -/
theorem msb_len (X : Bits) (hX : X.length = 128) : (msb 96 X).length = 96 := by
  simp [msb, hX]

theorem lsb_len (X : Bits) (hX : X.length = 128) : (lsb 32 X).length = 32 := by
  simp [lsb, hX]

theorem msb_lsb (X : Bits) (hX : X.length = 128) : msb 96 X ++ lsb 32 X = X := by
  unfold msb lsb
  rw [hX]
  exact List.take_append_drop 96 X

theorem str_int (y : Bits) (hy : y.length = 32) : str 32 (int y) = y := by
  apply int_inj _ _ (by rw [length_str, hy])
  rw [int_str]
  have := int_lt y
  rw [hy] at this
  exact Nat.mod_eq_of_lt this

theorem msb_append (A B : Bits) (hA : A.length = 96) : msb 96 (A ++ B) = A := by
  simp [msb, hA]

theorem lsb_append (A B : Bits) (hB : B.length = 32) (hA : A.length = 96) : lsb 32 (A ++ B) = B := by
  unfold lsb
  simp [hA, hB]

theorem inc_iterate (X : Block) (k : ℕ) :
    inc^[k] X = Block.ofBits (msb 96 X.toBits ++
      str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)) := by
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.add_zero]
    have := int_lt (lsb 32 X.toBits)
    rw [lsb_len _ (length_toBits X)] at this
    rw [Nat.mod_eq_of_lt this, str_int _ (lsb_len _ (length_toBits X)), msb_lsb _ (length_toBits X),
      ofBits_toBits]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold inc
    have hl : (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
      simp [hA, length_str]
    rw [toBits_ofBits _ hl, msb_append _ _ hA, lsb_append _ _ (length_str _ _) hA, int_str]
    congr 3
    omega

/-! ## the collision set -/
theorem inc_msb (X : Block) (k : ℕ) : msb 96 (inc^[k] X).toBits = msb 96 X.toBits := by
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  have hl : (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
    simp [hA, length_str]
  rw [inc_iterate, toBits_ofBits _ hl, msb_append _ _ hA]

theorem inc_lsb (X : Block) (k : ℕ) :
    int (lsb 32 (inc^[k] X).toBits) = (int (lsb 32 X.toBits) + k) % 2 ^ 32 := by
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  have hl : (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
    simp [hA, length_str]
  rw [inc_iterate, toBits_ofBits _ hl, lsb_append _ _ (length_str _ _) hA, int_str, Nat.mod_mod]

theorem inc_iter_inj (k : ℕ) : Function.Injective (inc^[k] : Block → Block) := by
  intro X Y h
  have h1 := inc_msb X k
  have h2 := inc_msb Y k
  have h3 := inc_lsb X k
  have h4 := inc_lsb Y k
  rw [h] at h1 h3
  have e1 : msb 96 X.toBits = msb 96 Y.toBits := by rw [← h1, h2]
  have a := int_lt (lsb 32 X.toBits)
  have b := int_lt (lsb 32 Y.toBits)
  rw [lsb_len _ (length_toBits X)] at a
  rw [lsb_len _ (length_toBits Y)] at b
  have e2 : int (lsb 32 X.toBits) = int (lsb 32 Y.toBits) := by
    have : (int (lsb 32 X.toBits) + k) % 2 ^ 32 = (int (lsb 32 Y.toBits) + k) % 2 ^ 32 := by
      rw [← h3, ← h4]
    have := Nat.ModEq.add_right_cancel' k this
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at this
  have e3 : lsb 32 X.toBits = lsb 32 Y.toBits :=
    int_inj _ _ (by rw [lsb_len _ (length_toBits X), lsb_len _ (length_toBits Y)]) e2
  apply toBits_inj
  rw [← msb_lsb _ (length_toBits X), ← msb_lsb _ (length_toBits Y), e1, e3]

/-! ## Copied from eq_25 / eq_26 (IOM.G0): the fresh world -/
abbrev Q := Bits × Bits × Bits

noncomputable def D : ℕ → PMF (List Block)
  | 0 => PMF.pure []
  | n + 1 => randBlock.bind fun S => (D n).map (S :: ·)

noncomputable def cnt (L : Block) (x : Q) : List Block :=
  (List.range (blockLen 128 x.2.2 + 1)).map fun j => inc^[j] (initCounter L x.1)

noncomputable def rf (τ : ℕ) (L : Block) (x : Q) (Ss : List Block) : Bits × Bits :=
  let C := xorBits x.2.2 (msb x.2.2.length (((Ss.drop 1).map Block.toBits).flatten))
  (C, msb τ ((Ss.headD 0 ^^^ ghash L x.2.1 C).toBits))

noncomputable def rep (τ : ℕ) (L : Block) (x : Q) : PMF (Bits × Bits) :=
  (D (blockLen 128 x.2.2 + 1)).map (rf τ L x)

theorem randBlock_xor (c : Block) : randBlock.map (· ^^^ c) = randBlock := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (b ^^^ c)]
  · have h1 : (b ^^^ c) ^^^ c = b := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [if_pos h1.symm]
    simp only [randBlock, PMF.uniformOfFintype_apply]
  · intro a ha
    have : b ≠ a ^^^ c := by
      intro h; apply ha
      rw [h]; simp [BitVec.xor_assoc]
    simp [this]

theorem shift_inv {β γ : Type} (Dm : PMF β) (δ : β → Block) (F : Block → β → γ) :
    randBlock.bind (fun S => Dm.map (fun b => F (S ^^^ δ b) b)) =
      randBlock.bind (fun S => Dm.map (fun b => F S b)) := by
  have e : ∀ G : Block → β → γ, randBlock.bind (fun S => Dm.map (fun b => G S b)) =
      Dm.bind (fun b => randBlock.map (fun S => G S b)) := by
    intro G
    exact PMF.bind_comm randBlock Dm _
  rw [e, e]
  refine congrArg (PMF.bind Dm) (funext fun b => ?_)
  have h := randBlock_xor (δ b)
  calc randBlock.map (fun S => F (S ^^^ δ b) b) = (randBlock.map (· ^^^ δ b)).map (fun S => F S b) := by
        rw [PMF.map_comp]; rfl
    _ = randBlock.map (fun S => F S b) := by rw [h]

theorem rep_eq (τ : ℕ) (L : Block) (x : Q) :
    rep τ L x = randBlock.bind fun S => (D (blockLen 128 x.2.2)).map (fun Ss => rf τ L x (S :: Ss)) := by
  unfold rep
  rw [D, PMF.map_bind]
  refine congrArg (PMF.bind randBlock) (funext fun S => ?_)
  rw [PMF.map_comp]
  rfl

def Cf (x : Q) (Ss : List Block) : Bits :=
  xorBits x.2.2 (msb x.2.2.length ((Ss.map Block.toBits).flatten))

noncomputable def δ (L L' : Block) (x : Q) (Ss : List Block) : Block :=
  ghash L x.2.1 (Cf x Ss) ^^^ ghash L' x.2.1 (Cf x Ss)

theorem rf_cons (τ : ℕ) (L : Block) (x : Q) (S : Block) (Ss : List Block) :
    rf τ L x (S :: Ss) = (Cf x Ss, msb τ ((S ^^^ ghash L x.2.1 (Cf x Ss)).toBits)) := by
  simp [rf, Cf]

theorem K2 (τ : ℕ) (L L' : Block) (x : Q) : rep τ L' x = rep τ L x := by
  rw [rep_eq, rep_eq]
  have key : ∀ S Ss, rf τ L' x (S :: Ss) = rf τ L x ((S ^^^ δ L L' x Ss) :: Ss) := by
    intro S Ss
    rw [rf_cons, rf_cons, δ]
    congr 3
    rw [BitVec.xor_assoc, BitVec.xor_assoc]
    generalize ghash L x.2.1 (Cf x Ss) = a
    generalize ghash L' x.2.1 (Cf x Ss) = b
    congr 1
    rw [BitVec.xor_comm b a, ← BitVec.xor_assoc a a b, BitVec.xor_self, BitVec.zero_xor]
  simp only [key]
  exact shift_inv (D (blockLen 128 x.2.2)) (δ L L' x) (fun S Ss => rf τ L x (S :: Ss))

noncomputable def rep0 (τ : ℕ) (x : Q) : PMF (Bits × Bits) := rep τ 0 x

theorem D_support (n : ℕ) : ∀ l ∈ (D n).support, l.length = n := by
  induction n with
  | zero => intro l hl; simp [D] at hl; simp [hl]
  | succ n ih =>
    intro l hl
    rw [D, PMF.mem_support_bind_iff] at hl
    obtain ⟨S, _, hS⟩ := hl
    rw [PMF.mem_support_map_iff] at hS
    obtain ⟨l', hl', rfl⟩ := hS
    simp [ih l' hl']

theorem length_xorBits (X Y : Bits) : (xorBits X Y).length = min X.length Y.length := by
  simp [xorBits]

theorem len_le_blockLen (N : Bits) : N.length ≤ 128 * blockLen 128 N := by
  unfold blockLen
  have := Nat.le_ceil ((N.length : ℚ) / 128)
  have h2 : (N.length : ℚ) ≤ 128 * (⌈(N.length : ℚ) / 128⌉₊ : ℚ) := by
    rw [div_le_iff₀ (by norm_num)] at this; linarith
  exact_mod_cast h2

theorem length_flatten_toBits (Ss : List Block) : ((Ss.map Block.toBits).flatten).length = 128 * Ss.length := by
  induction Ss with
  | nil => simp
  | cons S Ss ih => simp [length_toBits, ih]; omega

theorem rep0_ok (τ : ℕ) (hτ : τ ≤ 128) (x : Q) : ∀ r ∈ (rep0 τ x).support, PrivReplyOk τ x r := by
  intro r hr
  unfold rep0 rep at hr
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨l, hl, rfl⟩ := hr
  have hlen := D_support _ l hl
  obtain ⟨S, Ss, rfl⟩ : ∃ S Ss, l = S :: Ss := by
    cases l with
    | nil => simp at hlen
    | cons S Ss => exact ⟨S, Ss, rfl⟩
  simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
  rw [rf_cons]
  unfold PrivReplyOk
  constructor
  · simp only [Cf, length_xorBits, msb, List.length_take, length_flatten_toBits, hlen]
    have := len_le_blockLen x.2.2
    omega
  · simp only [msb, List.length_take, Block.toBits, List.length_ofFn]
    omega

theorem card_block : Fintype.card Block = 2 ^ 128 := by
  have := FinEnum.card_bitVec 128
  rw [FinEnum.card_eq_fintypeCard] at this
  exact this

theorem unif_outer {α : Type} [Fintype α] [Nonempty α] (s : Set α) :
    (PMF.uniformOfFintype α).toOuterMeasure s = (s.ncard : ENNReal) / (Fintype.card α : ENNReal) := by
  classical
  have : Fintype s := Fintype.ofFinite s
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Set.ncard_eq_toFinset_card' s, Set.toFinset_card]

noncomputable def cntsOf (t : List (Q × (Bits × Bits))) (L : Block) : List (List Block) :=
  t.map (fun p => cnt L p.1)

theorem ncard_exists_le {ι : Type} (l : List ι) (f : ι → Block → Prop) (g : ι → ℕ)
    (h : ∀ i ∈ l, {L : Block | f i L}.ncard ≤ g i) :
    {L : Block | ∃ i ∈ l, f i L}.ncard ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have e : {L : Block | ∃ j ∈ i :: l, f j L} = {L | f i L} ∪ {L | ∃ j ∈ l, f j L} := by
      ext L; simp
    rw [e]
    refine (Set.ncard_union_le _ _).trans ?_
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem ncard_of_probL (P : Block → Prop) (n : ℕ) (h : probL P ≤ (n : ℝ) / 2 ^ 128) :
    {L : Block | P L}.ncard ≤ n := by
  unfold probL at h
  have h2 := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 128)).1 h
  exact_mod_cast h2

theorem blockLen_le (M : Bits) (h : M.length ≤ 128 * (2 ^ 32 - 2)) : blockLen 128 M ≤ 2 ^ 32 - 2 := by
  unfold blockLen
  apply Nat.ceil_le.2
  rw [div_le_iff₀ (by norm_num)]
  have : (M.length : ℚ) ≤ 128 * (2 ^ 32 - 2 : ℕ) := by exact_mod_cast (by omega : M.length ≤ 128 * (2 ^ 32 - 2))
  push_cast [Nat.cast_sub (by norm_num : 2 ≤ 2 ^ 32)] at this ⊢
  linarith

/-- The resources of a transcript, as in `PrivResources`. -/
def Res (q σ ℓN : ℕ) (h : List (Q × (Bits × Bits))) : Prop :=
  let qs := h.map Prod.fst
  qs.length ≤ q ∧ (qs.map fun x => blockLen 128 x.2.2).sum ≤ σ ∧
      (∀ x ∈ qs, blockLen 128 x.1 ≤ ℓN) ∧ (qs.map Prod.fst).Nodup ∧
      ∀ x ∈ qs, ValidEncInput x.1 x.2.1 x.2.2

theorem countA (q σ ℓN : ℕ) (t : List (Q × (Bits × Bits))) (ht : Res q σ ℓN t) :
    {L : Block | ∃ Is ∈ cntsOf t L, (0 : Block) ∈ Is}.ncard ≤ (σ + q) * (ℓN + 1) := by
  obtain ⟨hq, hσ, hℓ, hnd, hv⟩ := ht
  set qs := t.map Prod.fst with hqs
  have e : {L : Block | ∃ Is ∈ cntsOf t L, (0 : Block) ∈ Is} =
      {L : Block | ∃ x ∈ qs, ∃ j ∈ List.range (blockLen 128 x.2.2 + 1), inc^[j] (initCounter L x.1) = 0} := by
    ext L
    simp only [cntsOf, cnt, Set.mem_setOf_eq, List.mem_map, qs]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, hz⟩
      rw [List.mem_map] at hz
      obtain ⟨j, hj, hj0⟩ := hz
      exact ⟨p.1, ⟨p, hp, rfl⟩, j, hj, hj0⟩
    · rintro ⟨x, ⟨p, hp, rfl⟩, j, hj, hj0⟩
      exact ⟨_, ⟨p, hp, rfl⟩, List.mem_map.2 ⟨j, hj, hj0⟩⟩
  rw [e]
  have hx : ∀ x ∈ qs, {L : Block | ∃ j ∈ List.range (blockLen 128 x.2.2 + 1), inc^[j] (initCounter L x.1) = 0}.ncard
      ≤ (blockLen 128 x.2.2 + 1) * (ℓN + 1) := by
    intro x hxq
    refine (ncard_exists_le (List.range (blockLen 128 x.2.2 + 1)) (fun j L => inc^[j] (initCounter L x.1) = 0)
      (fun _ => ℓN + 1) ?_).trans ?_
    · intro j hj
      have hj' := List.mem_range.1 hj
      have hv' := hv x hxq
      have hb := blockLen_le x.2.2 hv'.2.2
      have hc := IOM.caseA_prob_le x.1 hv'.1 ℓN j (hℓ x hxq) (by omega)
      by_cases h96 : x.1.length = 96
      · have := hc.2 h96
        apply ncard_of_probL; rw [this]; positivity
      · exact ncard_of_probL _ _ (by push_cast; exact hc.1 h96)
    · simp
  refine (ncard_exists_le qs _ (fun x => (blockLen 128 x.2.2 + 1) * (ℓN + 1)) hx).trans ?_
  have : (qs.map fun x => (blockLen 128 x.2.2 + 1) * (ℓN + 1)).sum =
      ((qs.map fun x => blockLen 128 x.2.2).sum + qs.length) * (ℓN + 1) := by
    clear hx hσ hq hnd hv hℓ
    induction qs with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

theorem ncard_exists_range_le (n : ℕ) (f : ℕ → Block → Prop) (g : ℕ → ℕ)
    (h : ∀ i < n, {L : Block | f i L}.ncard ≤ g i) :
    {L : Block | ∃ i < n, f i L}.ncard ≤ ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : {L : Block | ∃ i < n + 1, f i L} = {L | ∃ i < n, f i L} ∪ {L | f n L} := by
      ext L; simp only [Set.mem_setOf_eq, Set.mem_union]
      constructor
      · rintro ⟨i, hi, hf⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact Or.inl ⟨i, h, hf⟩
        · subst h; exact Or.inr hf
      · rintro (⟨i, hi, hf⟩ | hf)
        · exact ⟨i, by omega, hf⟩
        · exact ⟨n, by omega, hf⟩
    rw [e, Finset.sum_range_succ]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega)))

noncomputable def XX (qs : List Q) (i : ℕ) : Q := qs.getD i default

theorem getElem?_eq_XX (qs : List Q) (i : ℕ) (hi : i < qs.length) : qs[i]? = some (XX qs i) := by
  unfold XX
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem pair_count (c ℓN : ℕ) (hc : c = 2 ^ 22 * (ℓN + 1)) (x y : Q) (hne : x.1 ≠ y.1)
    (hx : ValidEncInput x.1 x.2.1 x.2.2) (hy : ValidEncInput y.1 y.2.1 y.2.2)
    (hℓx : blockLen 128 x.1 ≤ ℓN) (hℓy : blockLen 128 y.1 ≤ ℓN) :
    {L : Block | ∃ I ∈ cnt L x, I ∈ cnt L y}.ncard ≤ (blockLen 128 x.2.2 + 1 + blockLen 128 y.2.2) * c := by
  have bx := blockLen_le x.2.2 hx.2.2
  have by' := blockLen_le y.2.2 hy.2.2
  have e : {L : Block | ∃ I ∈ cnt L x, I ∈ cnt L y} ⊆
      {L : Block | ∃ d < blockLen 128 x.2.2 + 1, inc^[d] (initCounter L x.1) = initCounter L y.1} ∪
      {L : Block | ∃ d < blockLen 128 y.2.2, initCounter L x.1 = inc^[d + 1] (initCounter L y.1)} := by
    intro L ⟨I, hI, hI'⟩
    simp only [cnt, List.mem_map, List.mem_range] at hI hI'
    obtain ⟨j, hj, rfl⟩ := hI
    obtain ⟨j', hj', hjj⟩ := hI'
    by_cases h : j' ≤ j
    · left
      refine ⟨j - j', by omega, ?_⟩
      apply inc_iter_inj j'
      rw [← Function.iterate_add_apply, Nat.add_comm, Nat.sub_add_cancel h]
      exact hjj.symm
    · right
      refine ⟨j' - j - 1, by omega, ?_⟩
      apply inc_iter_inj j
      rw [← Function.iterate_add_apply, show j + (j' - j - 1 + 1) = j' by omega]
      exact hjj.symm
  have hfin1 : ({L : Block | ∃ d < blockLen 128 x.2.2 + 1, inc^[d] (initCounter L x.1) = initCounter L y.1} ∪
      {L : Block | ∃ d < blockLen 128 y.2.2, initCounter L x.1 = inc^[d + 1] (initCounter L y.1)}).Finite :=
    Set.toFinite _
  have hA : {L : Block | ∃ d < blockLen 128 x.2.2 + 1, inc^[d] (initCounter L x.1) = initCounter L y.1}.ncard
      ≤ (blockLen 128 x.2.2 + 1) * c := by
    refine (ncard_exists_range_le (blockLen 128 x.2.2 + 1) (fun d L => inc^[d] (initCounter L x.1) = initCounter L y.1)
      (fun _ => c) ?_).trans (by simp)
    intro d hd
    have h4 := (IOM.caseB_prob_le x.1 y.1 hne hx.1 hy.1 ℓN d 0 hℓx hℓy (by omega) (by omega)).2.2.2
    refine ncard_of_probL _ c ?_
    have hcc : ((c : ℕ) : ℝ) = 2 ^ 22 * ((ℓN : ℝ) + 1) := by rw [hc]; push_cast; ring
    rw [hcc]
    exact h4
  have hB : {L : Block | ∃ d < blockLen 128 y.2.2, initCounter L x.1 = inc^[d + 1] (initCounter L y.1)}.ncard
      ≤ blockLen 128 y.2.2 * c := by
    refine (ncard_exists_range_le (blockLen 128 y.2.2) (fun d L => initCounter L x.1 = inc^[d + 1] (initCounter L y.1))
      (fun _ => c) ?_).trans (by simp)
    intro d hd
    have h4 := (IOM.caseB_prob_le x.1 y.1 hne hx.1 hy.1 ℓN 0 (d + 1) hℓx hℓy (by omega) (by omega)).2.2.2
    refine ncard_of_probL _ c ?_
    have hcc : ((c : ℕ) : ℝ) = 2 ^ 22 * ((ℓN : ℝ) + 1) := by rw [hc]; push_cast; ring
    rw [hcc]
    exact h4
  calc _ ≤ _ := Set.ncard_le_ncard e hfin1
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ (blockLen 128 x.2.2 + 1) * c + blockLen 128 y.2.2 * c := Nat.add_le_add hA hB
    _ = _ := by ring

theorem fin_filter_sum (n : ℕ) (g : ℕ → ℕ) (i : Fin n) :
    ∑ i' : Fin n with i' < i, g i' = ∑ k ∈ Finset.range i, g k := by
  rw [Finset.sum_filter]
  have h := Fin.sum_univ_eq_sum_range (fun k => if k < (i : ℕ) then g k else 0) n
  have h2 : ∑ i' : Fin n, (if i' < i then g i' else 0) = ∑ i' : Fin n, (if (i' : ℕ) < (i : ℕ) then g i' else 0) := by
    apply Finset.sum_congr rfl; intro j _
    by_cases hj : (j : ℕ) < i
    · rw [if_pos (Fin.lt_def.2 hj), if_pos hj]
    · rw [if_neg (fun h => hj (Fin.lt_def.1 h)), if_neg hj]
  rw [h2, h, ← Finset.sum_filter]
  congr 1
  ext k; simp only [Finset.mem_filter, Finset.mem_range]
  have := i.2; omega

theorem sum_map_range (f : Q → ℕ) (qs : List Q) :
    (qs.map f).sum = ∑ i ∈ Finset.range qs.length, f (XX qs i) := by
  induction qs with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]
    simp [XX, add_comm]

theorem countB (q σ ℓN : ℕ) (t : List (Q × (Bits × Bits))) (ht : Res q σ ℓN t) :
    {L : Block | ∃ i i' : ℕ, i' < i ∧ ∃ Is ∈ (cntsOf t L)[i]?, ∃ Is' ∈ (cntsOf t L)[i']?,
      ∃ I ∈ Is, I ∈ Is'}.ncard ≤ 2 ^ 22 * (q - 1) * (σ + q) * (ℓN + 1) := by
  obtain ⟨hq, hσ, hℓ, hnd, hv⟩ := ht
  set qs := t.map Prod.fst with hqs
  set n := qs.length with hn
  set c := 2 ^ 22 * (ℓN + 1) with hc
  set m : ℕ → ℕ := fun i => blockLen 128 (XX qs i).2.2 with hm
  have hcnt : cntsOf t = fun L => qs.map (cnt L) := by
    funext L; simp [cntsOf, qs, List.map_map, Function.comp_def]
  have e : {L : Block | ∃ i i' : ℕ, i' < i ∧ ∃ Is ∈ (cntsOf t L)[i]?, ∃ Is' ∈ (cntsOf t L)[i']?,
      ∃ I ∈ Is, I ∈ Is'} ⊆ {L : Block | ∃ i < n, ∃ i' < i, ∃ I ∈ cnt L (XX qs i), I ∈ cnt L (XX qs i')} := by
    intro L ⟨i, i', hlt, Is, hIs, Is', hIs', I, hI, hI'⟩
    rw [hcnt] at hIs hIs'
    have key : ∀ (k : ℕ) (Js : List Block), Js ∈ (qs.map (cnt L))[k]? →
        k < n ∧ Js = cnt L (XX qs k) := by
      intro k Js hJ
      have hJ' : (qs.map (cnt L))[k]? = some Js := hJ
      rw [List.getElem?_map] at hJ'
      obtain ⟨x, hx, hxJ⟩ := Option.map_eq_some_iff.1 hJ'
      have hk : k < n := (List.getElem?_eq_some_iff.1 hx).1
      refine ⟨hk, ?_⟩
      rw [getElem?_eq_XX qs k hk] at hx
      rw [← hxJ, Option.some.inj hx]
    obtain ⟨hi, rfl⟩ := key i Is hIs
    obtain ⟨hi', rfl⟩ := key i' Is' hIs'
    exact ⟨i, hi, i', hlt, I, hI, hI'⟩
  have hXX : ∀ k (hk : k < n), XX qs k = qs[k] := by
    intro k hk
    have := getElem?_eq_XX qs k hk
    rw [List.getElem?_eq_getElem hk] at this
    exact (Option.some.inj this).symm
  have hpair : ∀ i < n, ∀ i' < i,
      {L : Block | ∃ I ∈ cnt L (XX qs i), I ∈ cnt L (XX qs i')}.ncard ≤ (m i + 1 + m i') * c := by
    intro i hi i' hi'
    have hne : (XX qs i).1 ≠ (XX qs i').1 := by
      have hp := List.pairwise_iff_getElem.1 hnd i' i (by simpa using (by omega : i' < n))
        (by simpa using hi) hi'
      rw [hXX i hi, hXX i' (by omega)]
      simpa using hp.symm
    refine pair_count c ℓN hc _ _ hne ?_ ?_ ?_ ?_
    · exact hv _ (by rw [hXX i hi]; exact List.getElem_mem _)
    · exact hv _ (by rw [hXX i' (by omega)]; exact List.getElem_mem _)
    · exact hℓ _ (by rw [hXX i hi]; exact List.getElem_mem _)
    · exact hℓ _ (by rw [hXX i' (by omega)]; exact List.getElem_mem _)
  have step1 : {L : Block | ∃ i < n, ∃ i' < i, ∃ I ∈ cnt L (XX qs i), I ∈ cnt L (XX qs i')}.ncard ≤
      ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range i, (m i + 1 + m i') * c := by
    refine ncard_exists_range_le n _ (fun i => ∑ i' ∈ Finset.range i, (m i + 1 + m i') * c) ?_
    intro i hi
    exact ncard_exists_range_le i (fun i' L => ∃ I ∈ cnt L (XX qs i), I ∈ cnt L (XX qs i'))
      (fun i' => (m i + 1 + m i') * c) (fun i' hi' => hpair i hi i' hi')
  have hcount := IOM.caseB_count_eq_and_le n (fun i : Fin n => m i)
  have h1 : ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range i, (m i + 1 + m i') ≤
      ∑ i ∈ Finset.range n, (∑ k ∈ Finset.range i, (m k + 1) + i * (m i + 1)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, add_comm]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun k _ => Nat.le_succ _) _
  have h2 : ∑ i ∈ Finset.range n, (∑ k ∈ Finset.range i, (m k + 1) + i * (m i + 1)) =
      ∑ i : Fin n, (∑ i' : Fin n with i' < i, ((fun i : Fin n => m i) i' + 1) + (i : ℕ) * ((fun i : Fin n => m i) i + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ Finset.range i, (m k + 1) + i * (m i + 1)) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fin_filter_sum n (fun k => m k + 1) i]
  have hSg : ∑ i : Fin n, (fun i : Fin n => m i) i ≤ σ := by
    have := Fin.sum_univ_eq_sum_range m n
    simp only at this ⊢
    rw [this, ← sum_map_range (fun x => blockLen 128 x.2.2) qs]
    exact hσ
  have h3 := hcount.2 σ hSg
  have h4 : ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range i, (m i + 1 + m i') ≤ (q - 1) * (σ + q) := by
    refine h1.trans ?_
    rw [h2, hcount.1]
    refine h3.trans ?_
    exact Nat.mul_le_mul (by omega) (by omega)
  calc _ ≤ _ := Set.ncard_le_ncard e (Set.toFinite _)
    _ ≤ _ := step1
    _ = c * ∑ i ∈ Finset.range n, ∑ i' ∈ Finset.range i, (m i + 1 + m i') := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ => ?_
        ring
    _ ≤ c * ((q - 1) * (σ + q)) := Nat.mul_le_mul_left _ h4
    _ = 2 ^ 22 * (q - 1) * (σ + q) * (ℓN + 1) := by rw [hc]; ring

/-! ## The fresh oracle -/
theorem fr_ret (b : Bool) : freshRun (.ret b) = PMF.pure b := by
  simp [freshRun, OracleAdv.run, OracleAdv.runState, PMF.pure_map]

theorem fr_ret_true (b : Bool) : freshRun (.ret b) true = if b = true then 1 else 0 := by
  rw [fr_ret]; cases b <;> simp [PMF.pure_apply]

theorem fr_query (x : Block) (k : Block → OracleAdv Block Block) :
    freshRun (.query x k) = randBlock.bind fun y => freshRun (k y) := by
  simp only [freshRun, OracleAdv.run, OracleAdv.runState, PMF.bind_map, PMF.map_bind]
  rfl

theorem fr_sample (p : PMF ℕ) (k : ℕ → OracleAdv Block Block) :
    freshRun (.sample p k) = p.bind fun i => freshRun (k i) := by
  simp only [freshRun, OracleAdv.run, OracleAdv.runState, PMF.map_bind]

theorem fr_queryList (xs : List Block) (k : List Block → OracleAdv Block Block) :
    freshRun (queryList xs k) = (D xs.length).bind fun vs => freshRun (k vs) := by
  induction xs generalizing k with
  | nil => simp [queryList, D]
  | cons x xs ih =>
    rw [queryList, fr_query]
    simp only [ih]
    rw [List.length_cons, D, PMF.bind_bind]
    refine congrArg (PMF.bind randBlock) (funext fun S => ?_)
    rw [PMF.bind_map]
    rfl

/-! ## Expectations -/
noncomputable def ev {α : Type} (μ : PMF α) (f : α → ENNReal) : ENNReal := ∑' a, μ a * f a

theorem bind_true {α : Type} (μ : PMF α) (g : α → PMF Bool) :
    (μ.bind g) true = ev μ (fun a => g a true) := by
  rw [PMF.bind_apply]; rfl

theorem ev_bind {α β : Type} (p : PMF α) (g : α → PMF β) (f : β → ENNReal) :
    ev (p.bind g) f = ev p (fun a => ev (g a) f) := by
  unfold ev
  simp only [PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => tsum_congr fun b => ?_
  ring

theorem ev_pure {α : Type} (a : α) (f : α → ENNReal) : ev (PMF.pure a) f = f a := by
  unfold ev
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

theorem ev_mono {α : Type} (μ : PMF α) (f g : α → ENNReal) (h : ∀ a, f a ≤ g a) : ev μ f ≤ ev μ g :=
  ENNReal.tsum_le_tsum fun a => by gcongr; exact h a

theorem ev_mono_supp {α : Type} (μ : PMF α) (f g : α → ENNReal) (h : ∀ a ∈ μ.support, f a ≤ g a) :
    ev μ f ≤ ev μ g := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · gcongr; exact h a ha
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

theorem ev_const {α : Type} (μ : PMF α) (c : ENNReal) : ev μ (fun _ => c) = c := by
  unfold ev
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem ev_add {α : Type} (μ : PMF α) (f g : α → ENNReal) :
    ev μ (fun a => f a + g a) = ev μ f + ev μ g := by
  unfold ev
  simp_rw [mul_add]
  exact ENNReal.tsum_add

theorem ev_le_of {α : Type} (μ : PMF α) (f : α → ENNReal) (c : ENNReal) (h : ∀ a ∈ μ.support, f a ≤ c) :
    ev μ f ≤ c := by
  calc ev μ f ≤ ev μ (fun _ => c) := ev_mono_supp μ f _ h
    _ = c := ev_const μ c

theorem ev_one {α : Type} (μ : PMF α) (f : α → ENNReal) (h : ∀ a ∈ μ.support, 1 ≤ f a) : 1 ≤ ev μ f := by
  calc (1 : ENNReal) = ev μ (fun _ => 1) := (ev_const μ 1).symm
    _ ≤ ev μ f := ev_mono_supp μ _ f h

theorem ev_comm {α β : Type} (μ : PMF α) (ν : PMF β) (g : α → β → ENNReal) :
    ev μ (fun a => ev ν (fun b => g a b)) = ev ν (fun b => ev μ (fun a => g a b)) := by
  unfold ev
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => tsum_congr fun a => ?_
  ring

theorem ev_ind (P : Block → Prop) [DecidablePred P] :
    ev randBlock (fun L => if P L then 1 else 0) = (({L : Block | P L}.ncard : ℕ) : ENNReal) / 2 ^ 128 := by
  have e : ev randBlock (fun L => if P L then 1 else 0) = randBlock.toOuterMeasure {L | P L} := by
    unfold ev
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun L => ?_
    by_cases hL : P L
    · simp [hL, Set.indicator]
    · simp [hL, Set.indicator]
  rw [e]
  unfold randBlock
  rw [unif_outer, card_block]
  norm_num

theorem frac_le (n : ℕ) (x : ℝ) (h : (n : ℝ) / 2 ^ 128 ≤ x) :
    (n : ENNReal) / 2 ^ 128 ≤ ENNReal.ofReal x := by
  have e : (n : ENNReal) / 2 ^ 128 = ENNReal.ofReal ((n : ℝ) / 2 ^ 128) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
    simp
  rw [e]
  exact ENNReal.ofReal_le_ofReal h

end IOM.T2V.PartF
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartF
open IOM IOM.T2V
variable (τ q q' σ ℓN ℓA : ℕ) (L : Block)
/-! ## Unfolding the simulations -/
theorem simBad_ret (b : Bool) (h : Hist) : simBad τ q q' σ ℓN ℓA L (.ret b) h = .ret false := by
  rw [simBad.eq_def]

theorem simBad_sample (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist) :
    simBad τ q q' σ ℓN ℓA L (.sample p k) h = .sample p fun i => simBad τ q q' σ ℓN ℓA L (k i) h := by
  rw [simBad.eq_def]

theorem simBad_noguard (x : AuthQuery) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : ¬ Guard τ q q' σ ℓN ℓA h x) : simBad τ q q' σ ℓN ℓA L (.query x k) h = .ret false := by
  rw [simBad.eq_def]; dsimp only; rw [if_neg hg]

theorem simBad_enc (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) :
    simBad τ q q' σ ℓN ℓA L (.query (.inl (N, A, M)) k) h =
      if encColl L h N M then .ret true else
        queryList (pts L N (blockLen 128 M)) fun vs =>
          simBad τ q q' σ ℓN ℓA L (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
            (h ++ [(.inl (N, A, M), .inl (encReply τ L (vs.headD 0) vs.tail A M))]) := by
  rw [simBad.eq_def]; dsimp only; rw [if_pos hg]

theorem simBad_dec (y : Bits × Bits × Bits × Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr y)) :
    simBad τ q q' σ ℓN ℓA L (.query (.inr y) k) h =
      simBad τ q q' σ ℓN ℓA L (k (.inr none)) (h ++ [(.inr y, .inr none)]) := by
  rw [simBad.eq_def]; dsimp only; rw [if_pos hg]

theorem simK_ret (n : ℕ) (b : Bool) (h : Hist) : simK τ q q' σ ℓN ℓA L n (.ret b) h = .ret false := by
  rw [simK.eq_def]

theorem simK_sample (n : ℕ) (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist) :
    simK τ q q' σ ℓN ℓA L n (.sample p k) h = .sample p fun i => simK τ q q' σ ℓN ℓA L n (k i) h := by
  rw [simK.eq_def]

theorem simK_noguard (n : ℕ) (x : AuthQuery) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : ¬ Guard τ q q' σ ℓN ℓA h x) : simK τ q q' σ ℓN ℓA L n (.query x k) h = .ret false := by
  rw [simK.eq_def]; dsimp only; rw [if_neg hg]

theorem simK_enc (n : ℕ) (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) :
    simK τ q q' σ ℓN ℓA L n (.query (.inl (N, A, M)) k) h =
      if encColl L h N M then .ret false else
        queryList (pts L N (blockLen 128 M)) fun vs =>
          simK τ q q' σ ℓN ℓA L n (k (.inl (encReply τ L (vs.headD 0) vs.tail A M)))
            (h ++ [(.inl (N, A, M), .inl (encReply τ L (vs.headD 0) vs.tail A M))]) := by
  rw [simK.eq_def]; dsimp only; rw [if_pos hg]

theorem simK_dec0 (N A C T : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    simK τ q q' σ ℓN ℓA L 0 (.query (.inr (N, A, C, T)) k) h = decTest τ L h N A C T := by
  rw [simK.eq_def]; dsimp only; rw [if_pos hg]

theorem simK_decS (n : ℕ) (N A C T : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr (N, A, C, T))) :
    simK τ q q' σ ℓN ℓA L (n + 1) (.query (.inr (N, A, C, T)) k) h =
      simK τ q q' σ ℓN ℓA L n (k (.inr none)) (h ++ [(.inr (N, A, C, T), .inr none)]) := by
  rw [simK.eq_def]; dsimp only; rw [if_pos hg]

end IOM.T2V.PartF
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartF
open IOM IOM.T2V
/-! ## The L-free transcript processes -/
/-- The transcript of `A` against the fresh world, independent of `L`: encryption replies `rep0`,
decryption replies `⊥`; it stops when the guard fails. -/
noncomputable def runH (τ q q' σ ℓN ℓA : ℕ) : AuthAdv → Hist → PMF Hist
  | .ret _, h => PMF.pure h
  | .sample p k, h => p.bind fun i => runH τ q q' σ ℓN ℓA (k i) h
  | .query x k, h =>
    if Guard τ q q' σ ℓN ℓA h x then
      match x with
      | .inl (N, A, M) => (rep0 τ (N, A, M)).bind fun r =>
          runH τ q q' σ ℓN ℓA (k (.inl r)) (h ++ [(.inl (N, A, M), .inl r)])
      | .inr y => runH τ q q' σ ℓN ℓA (k (.inr none)) (h ++ [(.inr y, .inr none)])
    else PMF.pure h

/-- As `runH`, stopping at the `n`-th decryption query (from 0) and returning the history before it
together with that query. -/
noncomputable def runK (τ q q' σ ℓN ℓA : ℕ) :
    ℕ → AuthAdv → Hist → PMF (Option (Hist × (Bits × Bits × Bits × Bits)))
  | _, .ret _, _ => PMF.pure none
  | n, .sample p k, h => p.bind fun i => runK τ q q' σ ℓN ℓA n (k i) h
  | n, .query x k, h =>
    if Guard τ q q' σ ℓN ℓA h x then
      match x with
      | .inl (N, A, M) => (rep0 τ (N, A, M)).bind fun r =>
          runK τ q q' σ ℓN ℓA n (k (.inl r)) (h ++ [(.inl (N, A, M), .inl r)])
      | .inr y =>
        match n with
        | 0 => PMF.pure (some (h, y))
        | n + 1 => runK τ q q' σ ℓN ℓA n (k (.inr none)) (h ++ [(.inr y, .inr none)])
    else PMF.pure none

end IOM.T2V.PartF
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartF
open IOM IOM.T2V
variable (τ q q' σ ℓN ℓA : ℕ)
theorem runH_ret (b : Bool) (h : Hist) : runH τ q q' σ ℓN ℓA (.ret b) h = PMF.pure h := by
  rw [runH.eq_def]

theorem runH_sample (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist) :
    runH τ q q' σ ℓN ℓA (.sample p k) h = p.bind fun i => runH τ q q' σ ℓN ℓA (k i) h := by
  rw [runH.eq_def]

theorem runH_noguard (x : AuthQuery) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : ¬ Guard τ q q' σ ℓN ℓA h x) : runH τ q q' σ ℓN ℓA (.query x k) h = PMF.pure h := by
  rw [runH.eq_def]; dsimp only; rw [if_neg hg]

theorem runH_enc (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) :
    runH τ q q' σ ℓN ℓA (.query (.inl (N, A, M)) k) h = (rep0 τ (N, A, M)).bind fun r =>
          runH τ q q' σ ℓN ℓA (k (.inl r)) (h ++ [(.inl (N, A, M), .inl r)]) := by
  rw [runH.eq_def]; dsimp only; rw [if_pos hg]

theorem runH_dec (y : Bits × Bits × Bits × Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr y)) :
    runH τ q q' σ ℓN ℓA (.query (.inr y) k) h =
      runH τ q q' σ ℓN ℓA (k (.inr none)) (h ++ [(.inr y, .inr none)]) := by
  rw [runH.eq_def]; dsimp only; rw [if_pos hg]

theorem runK_ret (n : ℕ) (b : Bool) (h : Hist) : runK τ q q' σ ℓN ℓA n (.ret b) h = PMF.pure none := by
  rw [runK.eq_def]

theorem runK_sample (n : ℕ) (p : PMF ℕ) (k : ℕ → AuthAdv) (h : Hist) :
    runK τ q q' σ ℓN ℓA n (.sample p k) h = p.bind fun i => runK τ q q' σ ℓN ℓA n (k i) h := by
  rw [runK.eq_def]

theorem runK_noguard (n : ℕ) (x : AuthQuery) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : ¬ Guard τ q q' σ ℓN ℓA h x) : runK τ q q' σ ℓN ℓA n (.query x k) h = PMF.pure none := by
  rw [runK.eq_def]; dsimp only; rw [if_neg hg]

theorem runK_enc (n : ℕ) (N A M : Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inl (N, A, M))) :
    runK τ q q' σ ℓN ℓA n (.query (.inl (N, A, M)) k) h = (rep0 τ (N, A, M)).bind fun r =>
          runK τ q q' σ ℓN ℓA n (k (.inl r)) (h ++ [(.inl (N, A, M), .inl r)]) := by
  rw [runK.eq_def]; dsimp only; rw [if_pos hg]

theorem runK_dec0 (y : Bits × Bits × Bits × Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr y)) :
    runK τ q q' σ ℓN ℓA 0 (.query (.inr y) k) h = PMF.pure (some (h, y)) := by
  rw [runK.eq_def]; dsimp only; rw [if_pos hg]

theorem runK_decS (n : ℕ) (y : Bits × Bits × Bits × Bits) (k : AuthReply → AuthAdv) (h : Hist)
    (hg : Guard τ q q' σ ℓN ℓA h (.inr y)) :
    runK τ q q' σ ℓN ℓA (n + 1) (.query (.inr y) k) h =
      runK τ q q' σ ℓN ℓA n (k (.inr none)) (h ++ [(.inr y, .inr none)]) := by
  rw [runK.eq_def]; dsimp only; rw [if_pos hg]

end IOM.T2V.PartF
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartF
open IOM IOM.T2V
/-! ## The encryption step in the fresh world -/
theorem pts_length (L : Block) (N : Bits) (m : ℕ) : (pts L N m).length = m + 1 := by
  simp [pts]

theorem rf_eq (τ : ℕ) (L : Block) (N A M : Bits) (vs : List Block) :
    rf τ L (N, A, M) vs = encReply τ L (vs.headD 0) vs.tail A M := by
  simp only [rf, encReply, List.drop_one]

/-- The reply to an encryption query in the fresh world has the law `rep0`, whatever `L`. -/
theorem enc_step {β : Type} (τ : ℕ) (L : Block) (N A M : Bits) (Φ : Bits × Bits → PMF β) :
    (D (blockLen 128 M + 1)).bind (fun vs => Φ (encReply τ L (vs.headD 0) vs.tail A M)) =
      (rep0 τ (N, A, M)).bind Φ := by
  rw [rep0, K2 τ L 0 (N, A, M), rep, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun vs => ?_)
  simp only [Function.comp_apply, rf_eq]

/-! ## Good bookkeeping (adapted from corollary_4/PartS, PartK2) -/
theorem getElem_fst_irrel (h : Hist) (x : AuthQuery) (r r' : AuthReply) (i : ℕ)
    (hi : i < (h ++ [(x, r)]).length) (hi' : i < (h ++ [(x, r')]).length) :
    (h ++ [(x, r)])[i].1 = (h ++ [(x, r')])[i].1 := by
  simp only [List.getElem_append]
  split_ifs with hh
  · rfl
  · simp

theorem getElem_irrel (h : Hist) (x : AuthQuery) (r r' : AuthReply) (i : ℕ)
    (hi : i < (h ++ [(x, r)]).length) (hi' : i < (h ++ [(x, r')]).length) (hl : i < h.length) :
    (h ++ [(x, r)])[i] = (h ++ [(x, r')])[i] := by
  simp only [List.getElem_append_left hl]

theorem good_reply_irrel (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (x : AuthQuery) (r r' : AuthReply)
    (hg : Good τ q q' σ ℓN ℓA (h ++ [(x, r)])) :
    Good τ q q' σ ℓN ℓA (h ++ [(x, r')]) := by
  unfold Good AuthTranscriptOk at hg ⊢
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil] at hg ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hg
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ?_⟩
  intro i j hi hj hij N A M C T h1 h2
  have hi0 : i < h.length := by
    simp only [List.length_append, List.length_singleton] at hj
    omega
  have hi1 : i < (h ++ [(x, r)]).length := by simp only [List.length_append, List.length_singleton]; omega
  have hj1 : j < (h ++ [(x, r)]).length := by
    simp only [List.length_append, List.length_singleton] at hj ⊢; omega
  have e1 := getElem_irrel h x r r' i hi1 hi hi0
  have e2 := getElem_fst_irrel h x r r' j hj1 hj
  have := a10 i j (by omega) (by omega) hij N A M C T (by rw [e1]; exact h1) (by rw [e1]; exact h2)
  rw [← e2]; exact this

theorem good_append_left (τ q q' σ ℓN ℓA : ℕ) (h l : Hist)
    (hg : Good τ q q' σ ℓN ℓA (h ++ l)) : Good τ q q' σ ℓN ℓA h := by
  unfold Good AuthTranscriptOk at hg ⊢
  simp only [List.filterMap_append, List.length_append, List.map_append, List.sum_append,
    List.mem_append, List.nodup_append] at hg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hg
  refine ⟨by omega, by omega, by omega, fun x hx => a4 x (Or.inl hx), fun y hy => a5 y (Or.inl hy),
    a6.1, fun x hx => a7 x (Or.inl hx), fun y hy => a8 y (Or.inl hy), a9.1, ?_⟩
  intro i j hi hj hij N A M C T h1 h2
  have := a10 i j (by omega) (by omega) hij N A M C T (by simpa [List.getElem_append_left hi] using h1)
    (by simpa [List.getElem_append_left hi] using h2)
  simpa [List.getElem_append_left hj] using this

theorem good_nil (τ q q' σ ℓN ℓA : ℕ) : Good τ q q' σ ℓN ℓA [] := by
  unfold Good AuthTranscriptOk
  simp

theorem encRecs_append (h l : Hist) : encRecs (h ++ l) = encRecs h ++ encRecs l := by
  induction h with
  | nil => simp [encRecs]
  | cons a t ih =>
    obtain ⟨q, r⟩ := a
    rcases q with ⟨N, A, M⟩ | y
    · rcases r with ⟨C, T⟩ | o
      · simp [encRecs, ih]
      · simp [encRecs, ih]
    · simp [encRecs, ih]

theorem encRecs_inl (h : Hist) (N A M : Bits) (y : Bits × Bits) :
    encRecs (h ++ [(.inl (N, A, M), .inl y)]) = encRecs h ++ [(N, A, M, y.1, y.2)] := by
  rw [encRecs_append]
  simp [encRecs]

theorem encRecs_inr (h : Hist) (x : Bits × Bits × Bits × Bits) :
    encRecs (h ++ [(.inr x, .inr none)]) = encRecs h := by
  rw [encRecs_append]
  simp [encRecs]

theorem encRecs_mid (h1 h2 : Hist) (N A M C T : Bits) :
    encRecs (h1 ++ (.inl (N, A, M), .inl (C, T)) :: h2) = encRecs h1 ++ (N, A, M, C, T) :: encRecs h2 := by
  rw [encRecs_append]
  simp [encRecs]

theorem mem_encRecs (h : Hist) (e : Bits × Bits × Bits × Bits × Bits) (he : e ∈ encRecs h) :
    ((Sum.inl (e.1, e.2.1, e.2.2.1) : AuthQuery),
      (Sum.inl (e.2.2.2.1, e.2.2.2.2) : AuthReply)) ∈ h := by
  induction h with
  | nil => simp [encRecs] at he
  | cons a t ih =>
    obtain ⟨q, r⟩ := a
    rcases q with ⟨N, A, M⟩ | y
    · rcases r with ⟨C, T⟩ | o
      · simp only [encRecs, List.mem_cons] at he
        rcases he with he | he
        · subst he; simp
        · exact List.mem_cons_of_mem _ (ih he)
      · simp only [encRecs] at he
        exact List.mem_cons_of_mem _ (ih he)
    · simp only [encRecs] at he
      exact List.mem_cons_of_mem _ (ih he)

theorem encRecs_sublist (h : Hist) :
    ((encRecs h).map fun e => (e.1, e.2.1, e.2.2.1)).Sublist
      (h.filterMap fun z => z.1.getLeft?) := by
  induction h with
  | nil => simp [encRecs]
  | cons a t ih =>
    obtain ⟨q, r⟩ := a
    rcases q with ⟨N, A, M⟩ | y
    · rcases r with ⟨C, T⟩ | o
      · simp only [encRecs, List.map_cons, List.filterMap_cons]
        simpa using ih
      · simp only [encRecs, List.filterMap_cons]
        simpa using ih.cons _
    · simp only [encRecs, List.filterMap_cons]
      simpa using ih

/-- The encryption transcript of a history, as a privacy transcript. -/
def encT (h : Hist) : List (Q × (Bits × Bits)) :=
  (encRecs h).map fun e => ((e.1, e.2.1, e.2.2.1), (e.2.2.2.1, e.2.2.2.2))

theorem encT_fst (h : Hist) : (encT h).map Prod.fst = (encRecs h).map fun e => (e.1, e.2.1, e.2.2.1) := by
  simp [encT, Function.comp_def]

theorem good_res (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (hg : Good τ q q' σ ℓN ℓA h) :
    Res q σ ℓN (encT h) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hg
  have hs := encRecs_sublist h
  unfold Res
  simp only
  rw [encT_fst]
  refine ⟨hs.length_le.trans a1, ?_, fun x hx => (a4 x (hs.subset hx)).1, ?_,
    fun x hx => a7 x (hs.subset hx)⟩
  · refine le_trans ?_ a3
    exact (hs.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  · exact a6.sublist (hs.map Prod.fst)

theorem good_recs (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (hg : Good τ q q' σ ℓN ℓA h) :
    ((encRecs h).map fun e => blockLen 128 e.2.2.1).sum ≤ σ ∧ (encRecs h).length ≤ q ∧
      ∀ e ∈ encRecs h, ValidEncInput e.1 e.2.1 e.2.2.1 ∧ blockLen 128 e.1 ≤ ℓN ∧
        blockLen 128 e.2.1 + blockLen 128 e.2.2.1 ≤ ℓA := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hg
  have hs := encRecs_sublist h
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ a3
    have := (hs.map (fun x : Bits × Bits × Bits => blockLen 128 x.2.2)).sum_le_sum (fun _ _ => Nat.zero_le _)
    simpa [List.map_map, Function.comp_def] using this
  · have := hs.length_le
    simp only [List.length_map] at this
    omega
  · intro e he
    have hmem := hs.subset (List.mem_map_of_mem (f := fun e : Bits × Bits × Bits × Bits × Bits =>
      (e.1, e.2.1, e.2.2.1)) he)
    exact ⟨a7 _ hmem, (a4 _ hmem).1, (a4 _ hmem).2⟩

theorem good_dec (τ q q' σ ℓN ℓA : ℕ) (h : Hist) (y : Bits × Bits × Bits × Bits)
    (hg : Good τ q q' σ ℓN ℓA (h ++ [(.inr y, .inr none)])) :
    y.2.2.2.length = τ ∧ blockLen 128 y.1 ≤ ℓN ∧ blockLen 128 y.2.1 + blockLen 128 y.2.2.1 ≤ ℓA ∧
      ∀ e ∈ encRecs h, (e.1, e.2.1, e.2.2.2.1, e.2.2.2.2) ≠ y := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hg
  have hy : y ∈ (h ++ [((Sum.inr y : AuthQuery), (Sum.inr none : AuthReply))]).filterMap
      (fun z => z.1.getRight?) := by
    simp [List.filterMap_append]
  refine ⟨a8 y hy, (a5 y hy).1, (a5 y hy).2, ?_⟩
  intro e he heq
  have hm := mem_encRecs h e he
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hm
  have hi' : i < (h ++ [((Sum.inr y : AuthQuery), (Sum.inr none : AuthReply))]).length := by
    simp only [List.length_append]; omega
  have hj' : h.length < (h ++ [((Sum.inr y : AuthQuery), (Sum.inr none : AuthReply))]).length := by
    simp only [List.length_append, List.length_singleton]; omega
  have := a10 i h.length hi' hj' (by simpa using hi)
    e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
    (by rw [List.getElem_append_left hi, hie]) (by rw [List.getElem_append_left hi, hie])
  apply this
  simp [heq]

/-! ## badAdv in the fresh world -/
/-- Some encryption query of `t` had a counter collision with the history before it. -/
def Bad (L : Block) (t : Hist) : Prop :=
  ∃ h1 : Hist, ∃ N A M C T : Bits, ∃ h2 : Hist,
    t = h1 ++ (.inl (N, A, M), .inl (C, T)) :: h2 ∧ encColl L h1 N M

theorem runH_ext (τ q q' σ ℓN ℓA : ℕ) (A : AuthAdv) :
    ∀ h, ∀ t ∈ (runH τ q q' σ ℓN ℓA A h).support, ∃ h2, t = h ++ h2 := by
  induction A with
  | ret b =>
    intro h t ht
    rw [runH_ret, PMF.support_pure] at ht
    exact ⟨[], by simpa using ht⟩
  | sample p k ih =>
    intro h t ht
    rw [runH_sample, PMF.mem_support_bind_iff] at ht
    obtain ⟨i, _, hi⟩ := ht
    exact ih i h t hi
  | query x k ih =>
    intro h t ht
    by_cases hg : Guard τ q q' σ ℓN ℓA h x
    · rcases x with ⟨N, A', M⟩ | y
      · rw [runH_enc τ q q' σ ℓN ℓA N A' M k h hg, PMF.mem_support_bind_iff] at ht
        obtain ⟨r, _, hr⟩ := ht
        obtain ⟨h2, rfl⟩ := ih _ _ t hr
        exact ⟨(.inl (N, A', M), .inl r) :: h2, by simp⟩
      · rw [runH_dec τ q q' σ ℓN ℓA y k h hg] at ht
        obtain ⟨h2, rfl⟩ := ih _ _ t ht
        exact ⟨(.inr y, .inr none) :: h2, by simp⟩
    · rw [runH_noguard τ q q' σ ℓN ℓA x k h hg, PMF.support_pure] at ht
      exact ⟨[], by simpa using ht⟩

theorem runH_good (τ q q' σ ℓN ℓA : ℕ) (A : AuthAdv) :
    ∀ h, Good τ q q' σ ℓN ℓA h → ∀ t ∈ (runH τ q q' σ ℓN ℓA A h).support, Good τ q q' σ ℓN ℓA t := by
  induction A with
  | ret b =>
    intro h hh t ht
    rw [runH_ret, PMF.support_pure] at ht
    rw [ht]; exact hh
  | sample p k ih =>
    intro h hh t ht
    rw [runH_sample, PMF.mem_support_bind_iff] at ht
    obtain ⟨i, _, hi⟩ := ht
    exact ih i h hh t hi
  | query x k ih =>
    intro h hh t ht
    by_cases hg : Guard τ q q' σ ℓN ℓA h x
    · rcases x with ⟨N, A', M⟩ | y
      · rw [runH_enc τ q q' σ ℓN ℓA N A' M k h hg, PMF.mem_support_bind_iff] at ht
        obtain ⟨r, _, hr⟩ := ht
        exact ih _ _ (good_reply_irrel τ q q' σ ℓN ℓA h _ _ _ hg) t hr
      · rw [runH_dec τ q q' σ ℓN ℓA y k h hg] at ht
        exact ih _ _ hg t ht
    · rw [runH_noguard τ q q' σ ℓN ℓA x k h hg, PMF.support_pure] at ht
      rw [ht]; exact hh

theorem bad_main (τ q q' σ ℓN ℓA : ℕ) (L : Block) (A : AuthAdv) :
    ∀ h : Hist, freshRun (simBad τ q q' σ ℓN ℓA L A h) true ≤
      ev (runH τ q q' σ ℓN ℓA A h) (fun t => if Bad L t then 1 else 0) := by
  induction A with
  | ret b =>
    intro h
    rw [simBad_ret, fr_ret_true]; simp
  | sample p k ih =>
    intro h
    rw [simBad_sample, fr_sample, runH_sample, bind_true, ev_bind]
    exact ev_mono _ _ _ fun i => ih i h
  | query x k ih =>
    intro h
    by_cases hg : Guard τ q q' σ ℓN ℓA h x
    · rcases x with ⟨N, A', M⟩ | y
      · rw [simBad_enc τ q q' σ ℓN ℓA L N A' M k h hg, runH_enc τ q q' σ ℓN ℓA N A' M k h hg]
        by_cases hc : encColl L h N M
        · rw [if_pos hc, fr_ret_true, if_pos rfl]
          apply ev_one
          intro t ht
          rw [PMF.mem_support_bind_iff] at ht
          obtain ⟨r, _, hr⟩ := ht
          obtain ⟨h2, rfl⟩ := runH_ext τ q q' σ ℓN ℓA _ _ t hr
          rw [if_pos]
          exact ⟨h, N, A', M, r.1, r.2, h2, by simp, hc⟩
        · rw [if_neg hc, fr_queryList, pts_length,
            enc_step τ L N A' M (fun r => freshRun (simBad τ q q' σ ℓN ℓA L (k (.inl r))
              (h ++ [((Sum.inl (N, A', M) : AuthQuery), (Sum.inl r : AuthReply))]))), bind_true, ev_bind]
          exact ev_mono _ _ _ fun r => ih _ _
      · rw [simBad_dec τ q q' σ ℓN ℓA L y k h hg, runH_dec τ q q' σ ℓN ℓA y k h hg]
        exact ih _ _
    · rw [simBad_noguard τ q q' σ ℓN ℓA L x k h hg, fr_ret_true]; simp

/-! ## Counting the collisions: Cases (A), (B) -/
theorem idx_two {α : Type} (U V : List α) (X Y : α) (hY : Y ∈ U) :
    ∃ i i' : ℕ, i' < i ∧ (U ++ X :: V)[i]? = some X ∧ (U ++ X :: V)[i']? = some Y := by
  obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hY
  refine ⟨U.length, i', hi', ?_, ?_⟩
  · simp
  · rw [List.getElem?_append_left hi']; simp

theorem cnts_mid (L : Block) (h1 h2 : Hist) (N A M C T : Bits) :
    cntsOf (encT (h1 ++ (.inl (N, A, M), .inl (C, T)) :: h2)) L =
      cntsOf (encT h1) L ++ pts L N (blockLen 128 M) :: cntsOf (encT h2) L := by
  simp only [cntsOf, encT, encRecs_mid, List.map_append, List.map_cons]
  rfl

theorem pts_mem_cnts (L : Block) (h : Hist) (e : Bits × Bits × Bits × Bits × Bits) (he : e ∈ encRecs h) :
    pts L e.1 (blockLen 128 e.2.2.1) ∈ cntsOf (encT h) L := by
  simp only [cntsOf, encT, List.map_map, List.mem_map]
  exact ⟨e, he, rfl⟩

theorem bad_sub (L : Block) (t : Hist) (hb : Bad L t) :
    (∃ Is ∈ cntsOf (encT t) L, (0 : Block) ∈ Is) ∨
    (∃ i i' : ℕ, i' < i ∧ ∃ Is ∈ (cntsOf (encT t) L)[i]?, ∃ Is' ∈ (cntsOf (encT t) L)[i']?,
      ∃ I ∈ Is, I ∈ Is') := by
  obtain ⟨h1, N, A, M, C, T, h2, rfl, p, hp, hu⟩ := hb
  rw [cnts_mid]
  unfold usedPts at hu
  rcases List.mem_cons.1 hu with h0 | hu
  · left
    subst h0
    exact ⟨pts L N (blockLen 128 M), by simp, hp⟩
  · right
    obtain ⟨e', he', hpe⟩ := List.mem_flatMap.1 hu
    obtain ⟨i, i', hlt, hi, hi'⟩ := idx_two _ (cntsOf (encT h2) L) (pts L N (blockLen 128 M)) _
      (pts_mem_cnts L h1 e' he')
    exact ⟨i, i', hlt, _, hi, _, hi', p, hp, hpe⟩

theorem bad_count (τ q q' σ ℓN ℓA : ℕ) (t : Hist) (hg : Good τ q q' σ ℓN ℓA t) :
    {L : Block | Bad L t}.ncard ≤ (σ + q) * (ℓN + 1) + 2 ^ 22 * (q - 1) * (σ + q) * (ℓN + 1) := by
  have hr := good_res τ q q' σ ℓN ℓA t hg
  have hA := countA q σ ℓN (encT t) hr
  have hB := countB q σ ℓN (encT t) hr
  calc {L : Block | Bad L t}.ncard ≤ ({L : Block | ∃ Is ∈ cntsOf (encT t) L, (0 : Block) ∈ Is} ∪
        {L : Block | ∃ i i' : ℕ, i' < i ∧ ∃ Is ∈ (cntsOf (encT t) L)[i]?, ∃ Is' ∈ (cntsOf (encT t) L)[i']?,
          ∃ I ∈ Is, I ∈ Is'}).ncard :=
        Set.ncard_le_ncard (fun L hL => bad_sub L t hL) (Set.toFinite _)
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add hA hB

/-- Cases (A) and (B): eqs. (29), (30). -/
theorem bad_fresh_le (τ : ℕ) (hτ : τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv) :
    prOne (freshRun (badAdv τ q q' σ ℓN ℓA A)) ≤
      ((σ + q) * (ℓN + 1) + 2 ^ 22 * ((q - 1 : ℕ) : ℝ) * (σ + q) * (ℓN + 1)) / 2 ^ 128 := by
  have hb0 : (0 : ℝ) ≤ ((σ + q) * (ℓN + 1) + 2 ^ 22 * ((q - 1 : ℕ) : ℝ) * (σ + q) * (ℓN + 1)) / 2 ^ 128 := by
    positivity
  have key : freshRun (badAdv τ q q' σ ℓN ℓA A) true ≤
      ENNReal.ofReal (((σ + q) * (ℓN + 1) + 2 ^ 22 * ((q - 1 : ℕ) : ℝ) * (σ + q) * (ℓN + 1)) / 2 ^ 128) := by
    unfold badAdv
    rw [fr_query, bind_true]
    calc ev randBlock (fun L => freshRun (simBad τ q q' σ ℓN ℓA L A []) true)
        ≤ ev randBlock (fun L => ev (runH τ q q' σ ℓN ℓA A []) (fun t => if Bad L t then 1 else 0)) :=
          ev_mono _ _ _ fun L => bad_main τ q q' σ ℓN ℓA L A []
      _ = ev (runH τ q q' σ ℓN ℓA A []) (fun t => ev randBlock (fun L => if Bad L t then 1 else 0)) :=
          ev_comm _ _ _
      _ ≤ _ := by
          apply ev_le_of
          intro t ht
          have hg := runH_good τ q q' σ ℓN ℓA A [] (good_nil τ q q' σ ℓN ℓA) t ht
          rw [ev_ind]
          apply frac_le
          have hc := bad_count τ q q' σ ℓN ℓA t hg
          have hc' : (({L : Block | Bad L t}.ncard : ℕ) : ℝ) ≤
              (((σ + q) * (ℓN + 1) + 2 ^ 22 * (q - 1) * (σ + q) * (ℓN + 1) : ℕ) : ℝ) := by
            exact_mod_cast hc
          refine div_le_div_of_nonneg_right (hc'.trans (le_of_eq ?_)) (by positivity)
          push_cast
          ring
  unfold prOne
  exact ENNReal.toReal_le_of_le_ofReal hb0 key

end IOM.T2V.PartF
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
/-! ## PartF: the fresh world -/
alias bad_fresh_le := IOM.T2V.PartF.bad_fresh_le

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V.PartF
open IOM IOM.T2V
/-! ## testAdv in the fresh world -/
/-- Encryption records with `|C| = |M|` and `|T| = τ`. -/
def RecOk (τ : ℕ) (h : Hist) : Prop :=
  ∀ e ∈ encRecs h, e.2.2.2.1.length = e.2.2.1.length ∧ e.2.2.2.2.length = τ

theorem recOk_nil (τ : ℕ) : RecOk τ [] := by
  intro e he; simp [encRecs] at he

theorem runK_inv (τ : ℕ) (hτ : τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv) :
    ∀ n h, Good τ q q' σ ℓN ℓA h → RecOk τ h →
      ∀ o ∈ (runK τ q q' σ ℓN ℓA n A h).support, ∀ p, o = some p →
        Good τ q q' σ ℓN ℓA (p.1 ++ [(.inr p.2, .inr none)]) ∧ RecOk τ p.1 := by
  induction A with
  | ret b =>
    intro n h _ _ o ho p hp
    rw [runK_ret, PMF.support_pure] at ho
    rw [ho] at hp; cases hp
  | sample pr k ih =>
    intro n h hh hr o ho p hp
    rw [runK_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨i, _, hi⟩ := ho
    exact ih i n h hh hr o hi p hp
  | query x k ih =>
    intro n h hh hr o ho p hp
    by_cases hg : Guard τ q q' σ ℓN ℓA h x
    · rcases x with ⟨N, A', M⟩ | y
      · rw [runK_enc τ q q' σ ℓN ℓA n N A' M k h hg, PMF.mem_support_bind_iff] at ho
        obtain ⟨r, hrs, hr'⟩ := ho
        have hok := rep0_ok τ hτ (N, A', M) r hrs
        refine ih _ n _ (good_reply_irrel τ q q' σ ℓN ℓA h _ _ _ hg) ?_ o hr' p hp
        intro e he
        rw [encRecs_inl, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hr e he
        · exact ⟨hok.1, hok.2⟩
      · cases n with
        | zero =>
          rw [runK_dec0 τ q q' σ ℓN ℓA y k h hg, PMF.support_pure] at ho
          rw [ho] at hp; cases hp
          exact ⟨hg, hr⟩
        | succ n =>
          rw [runK_decS τ q q' σ ℓN ℓA n y k h hg] at ho
          refine ih _ n _ hg ?_ o ho p hp
          intro e he
          rw [encRecs_inr] at he
          exact hr e he
    · rw [runK_noguard τ q q' σ ℓN ℓA n x k h hg, PMF.support_pure] at ho
      rw [ho] at hp; cases hp

/-- The acceptance probability of the tested decryption query, given `L`. -/
noncomputable def wK (τ : ℕ) (L : Block) : Option (Hist × (Bits × Bits × Bits × Bits)) → ENNReal
  | none => 0
  | some p => freshRun (decTest τ L p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) true

theorem test_main (τ q q' σ ℓN ℓA : ℕ) (L : Block) (A : AuthAdv) :
    ∀ n (h : Hist), freshRun (simK τ q q' σ ℓN ℓA L n A h) true ≤
      ev (runK τ q q' σ ℓN ℓA n A h) (wK τ L) := by
  induction A with
  | ret b =>
    intro n h
    rw [simK_ret, fr_ret_true]; simp
  | sample p k ih =>
    intro n h
    rw [simK_sample, fr_sample, runK_sample, bind_true, ev_bind]
    exact ev_mono _ _ _ fun i => ih i n h
  | query x k ih =>
    intro n h
    by_cases hg : Guard τ q q' σ ℓN ℓA h x
    · rcases x with ⟨N, A', M⟩ | ⟨N, A', C, T⟩
      · rw [simK_enc τ q q' σ ℓN ℓA L n N A' M k h hg, runK_enc τ q q' σ ℓN ℓA n N A' M k h hg]
        by_cases hc : encColl L h N M
        · rw [if_pos hc, fr_ret_true]; simp
        · rw [if_neg hc, fr_queryList, pts_length,
            enc_step τ L N A' M (fun r => freshRun (simK τ q q' σ ℓN ℓA L n (k (.inl r))
              (h ++ [((Sum.inl (N, A', M) : AuthQuery), (Sum.inl r : AuthReply))]))), bind_true, ev_bind]
          exact ev_mono _ _ _ fun r => ih _ _ _
      · cases n with
        | zero =>
          rw [simK_dec0 τ q q' σ ℓN ℓA L N A' C T k h hg, runK_dec0 τ q q' σ ℓN ℓA _ k h hg, ev_pure]
          rfl
        | succ n =>
          rw [simK_decS τ q q' σ ℓN ℓA L n N A' C T k h hg, runK_decS τ q q' σ ℓN ℓA n _ k h hg]
          exact ih _ _ _
    · rw [simK_noguard τ q q' σ ℓN ℓA L n x k h hg, fr_ret_true]; simp

/-! ## One decryption query: counting over L -/
theorem xor_zero_right (X Z : Bits) (hl : X.length ≤ Z.length) (hz : ∀ b ∈ Z, b = false) :
    xorBits X Z = X := by
  induction X generalizing Z with
  | nil => simp [xorBits]
  | cons x X ih =>
    cases Z with
    | nil => simp at hl
    | cons z Z =>
      have hz0 : z = false := hz z (by simp)
      have := ih Z (by simp at hl; omega) (fun b hb => hz b (by simp [hb]))
      simp only [xorBits, List.zipWith_cons_cons] at this ⊢
      rw [this, hz0]; simp

theorem xor_solve (E X T : Bits) (hl : X.length ≤ E.length) (hT : T = xorBits E X) :
    X = xorBits E T := by
  induction E generalizing X T with
  | nil =>
    simp at hl; subst hl; simp [xorBits]
  | cons e E ih =>
    cases X with
    | nil => subst hT; simp [xorBits]
    | cons x X =>
      subst hT
      have := ih X (xorBits E X) (by simp at hl; omega) rfl
      simp only [xorBits, List.zipWith_cons_cons] at this ⊢
      rw [← this]
      cases e <;> cases x <;> simp

theorem xx_toBits (g : Block) (b : Bool) (hb : b ∈ (g ^^^ g).toBits) : b = false := by
  rw [BitVec.xor_self] at hb
  unfold Block.toBits at hb
  rw [List.mem_ofFn] at hb
  obtain ⟨i, rfl⟩ := hb
  simp

theorem msb_toBits_len (τ : ℕ) (hτ : τ ≤ 128) (w : Block) : (msb τ w.toBits).length = τ := by
  simp only [msb, List.length_take, length_toBits]; omega

theorem len_le_64 (n : ℕ) (h : n ≤ 128 * (2 ^ 32 - 2)) : n ≤ 2 ^ 64 - 1 := by
  norm_num at h ⊢; omega

theorem blockLen_congr (X Y : Bits) (h : X.length = Y.length) : blockLen 128 X = blockLen 128 Y := by
  unfold blockLen; rw [h]

/-- Case Q1 (eq. (34)): a nonce of an earlier encryption record. -/
theorem q1_count (τ : ℕ) (hτ : τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (h1 : Hist) (N A C T : Bits)
    (e : Bits × Bits × Bits × Bits × Bits)
    (hg : Good τ q q' σ ℓN ℓA (h1 ++ [(.inr (N, A, C, T), .inr none)])) (hrec : RecOk τ h1)
    (hl : encLookup h1 N = some e) (hd : decDom N A C) :
    {L : Block | q1Valid τ L N A C T e = true}.ncard * 2 ^ τ ≤ (ℓA + 1) * 2 ^ 128 := by
  obtain ⟨hT, _, hℓA, hnt⟩ := good_dec τ q q' σ ℓN ℓA h1 _ hg
  have hgood1 := good_append_left τ q q' σ ℓN ℓA h1 _ hg
  obtain ⟨_, _, hrecs⟩ := good_recs τ q q' σ ℓN ℓA h1 hgood1
  have he : e ∈ encRecs h1 := List.mem_of_find?_eq_some hl
  have heN : e.1 = N := by
    have := List.find?_some hl
    simpa using this
  obtain ⟨hv, _, heℓ⟩ := hrecs e he
  obtain ⟨hCM, heT⟩ := hrec e he
  by_cases hAC : (e.2.1, e.2.2.2.1) = (A, C)
  · have hempty : {L : Block | q1Valid τ L N A C T e = true} = ∅ := by
      ext L
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hq
      unfold q1Valid at hq
      rw [decide_eq_true_iff] at hq
      obtain ⟨_, hT'⟩ := hq
      obtain ⟨h1', h2'⟩ := Prod.mk.inj hAC
      rw [h1', h2'] at hT'
      rw [xor_zero_right e.2.2.2.2 (msb τ (ghash L A C ^^^ ghash L A C).toBits)
        (by rw [msb_toBits_len τ hτ, heT])
        (fun b hb => xx_toBits _ b (List.mem_of_mem_take hb))] at hT'
      apply hnt e he
      rw [heN, h1', h2', hT']
    rw [hempty]; simp
  · have hsub : {L : Block | q1Valid τ L N A C T e = true} ⊆
        {L : Block | msb τ (ghash L e.2.1 e.2.2.2.1 ^^^ ghash L A C).toBits = xorBits e.2.2.2.2 T} := by
      intro L hq
      simp only [Set.mem_setOf_eq] at hq ⊢
      unfold q1Valid at hq
      rw [decide_eq_true_iff] at hq
      exact xor_solve _ _ _ (by rw [msb_toBits_len τ hτ, heT]) hq.2
    have heℓ' : blockLen 128 e.2.1 + blockLen 128 e.2.2.2.1 ≤ ℓA := by
      rw [blockLen_congr _ _ hCM]; exact heℓ
    have hax := ghash_axu τ hτ e.2.1 e.2.2.2.1 A C ℓA hv.2.1 (by rw [hCM]; exact len_le_64 _ hv.2.2)
      hd.2.2.1 (len_le_64 _ hd.2.2.2) hAC heℓ' hℓA (xorBits e.2.2.2.2 T)
    calc {L : Block | q1Valid τ L N A C T e = true}.ncard * 2 ^ τ
        ≤ {L : Block | msb τ (ghash L e.2.1 e.2.2.2.1 ^^^ ghash L A C).toBits =
            xorBits e.2.2.2.2 T}.ncard * 2 ^ τ :=
          Nat.mul_le_mul_right _ (Set.ncard_le_ncard hsub (Set.toFinite _))
      _ ≤ _ := hax

/-- Cases (C), (D): `I'[0]` already used. -/
theorem none_count (τ q q' σ ℓN ℓA : ℕ) (h1 : Hist) (N A C T : Bits)
    (hg : Good τ q q' σ ℓN ℓA (h1 ++ [(.inr (N, A, C, T), .inr none)]))
    (hl : encLookup h1 N = none) (hd : decDom N A C) :
    {L : Block | initCounter L N ∈ usedPts L h1}.ncard ≤ (1 + 2 ^ 22 * (σ + q)) * (ℓN + 1) := by
  obtain ⟨_, hℓN, _, _⟩ := good_dec τ q q' σ ℓN ℓA h1 _ hg
  have hgood1 := good_append_left τ q q' σ ℓN ℓA h1 _ hg
  obtain ⟨hσ, hq, hrecs⟩ := good_recs τ q q' σ ℓN ℓA h1 hgood1
  have hne : ∀ e ∈ encRecs h1, e.1 ≠ N := by
    intro e he heq
    have := List.find?_eq_none.1 hl e he
    simp [heq] at this
  have hN : ValidNonce N := ⟨hd.1, hd.2.1⟩
  set c := 2 ^ 22 * (ℓN + 1) with hc
  have hsub : {L : Block | initCounter L N ∈ usedPts L h1} ⊆
      {L : Block | inc^[0] (initCounter L N) = 0} ∪
      {L : Block | ∃ e ∈ encRecs h1, ∃ j ∈ List.range (blockLen 128 e.2.2.1 + 1),
        inc^[j] (initCounter L e.1) = inc^[0] (initCounter L N)} := by
    intro L hL
    simp only [Set.mem_setOf_eq, usedPts, List.mem_cons, List.mem_flatMap] at hL
    rcases hL with h0 | ⟨e, he, hp⟩
    · left; exact h0
    · right
      unfold pts at hp
      obtain ⟨j, hj, hjeq⟩ := List.mem_map.1 hp
      exact ⟨e, he, j, hj, hjeq⟩
  have hA : {L : Block | inc^[0] (initCounter L N) = 0}.ncard ≤ ℓN + 1 := by
    have hcA := IOM.caseA_prob_le N hN ℓN 0 hℓN (by norm_num)
    by_cases h96 : N.length = 96
    · apply ncard_of_probL; rw [hcA.2 h96]; positivity
    · exact ncard_of_probL _ _ (by push_cast; exact hcA.1 h96)
  have hB : {L : Block | ∃ e ∈ encRecs h1, ∃ j ∈ List.range (blockLen 128 e.2.2.1 + 1),
        inc^[j] (initCounter L e.1) = inc^[0] (initCounter L N)}.ncard ≤
      ((encRecs h1).map fun e => (blockLen 128 e.2.2.1 + 1) * c).sum := by
    refine ncard_exists_le (encRecs h1) _ (fun e => (blockLen 128 e.2.2.1 + 1) * c) ?_
    intro e he
    obtain ⟨hv, hℓe, _⟩ := hrecs e he
    have hb := blockLen_le e.2.2.1 hv.2.2
    refine (ncard_exists_le (List.range (blockLen 128 e.2.2.1 + 1))
      (fun j L => inc^[j] (initCounter L e.1) = inc^[0] (initCounter L N)) (fun _ => c) ?_).trans
      (by simp)
    intro j hj
    have hj' := List.mem_range.1 hj
    have h4 := (IOM.caseB_prob_le e.1 N (hne e he) hv.1 hN ℓN j 0 hℓe hℓN (by omega) (by norm_num)).2.2.2
    refine ncard_of_probL _ c ?_
    have hcc : ((c : ℕ) : ℝ) = 2 ^ 22 * ((ℓN : ℝ) + 1) := by rw [hc]; push_cast; ring
    rw [hcc]
    exact h4
  have hsum : ((encRecs h1).map fun e => (blockLen 128 e.2.2.1 + 1) * c).sum =
      (((encRecs h1).map fun e => blockLen 128 e.2.2.1).sum + (encRecs h1).length) * c := by
    clear hB hrecs hσ hq hne
    induction encRecs h1 with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  calc {L : Block | initCounter L N ∈ usedPts L h1}.ncard
      ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ _ := Set.ncard_union_le _ _
    _ ≤ (ℓN + 1) + (σ + q) * c := by
        refine Nat.add_le_add hA (hB.trans ?_)
        rw [hsum]
        exact Nat.mul_le_mul_right _ (by omega)
    _ = (1 + 2 ^ 22 * (σ + q)) * (ℓN + 1) := by rw [hc]; ring

/-- The fresh query: `T` is hit by at most `2^{128−τ}` values of `E(I'[0])`. -/
theorem fresh_e0_count (τ : ℕ) (hτ : τ ≤ 128) (L : Block) (N A C T : Bits) (hT : T.length = τ) :
    {e0 : Block | decValid τ L e0 N A C T = true}.ncard ≤ 2 ^ (128 - τ) := by
  have hsub : {e0 : Block | decValid τ L e0 N A C T = true} ⊆
      (fun e0 : Block => e0 ^^^ ghash L A C) ⁻¹' {w : Block | msb τ w.toBits = T} := by
    intro e0 he
    simp only [Set.mem_setOf_eq, Set.mem_preimage] at he ⊢
    unfold decValid at he
    rw [decide_eq_true_iff] at he
    exact he.2.symm
  have hinj : Function.Injective (fun e0 : Block => e0 ^^^ ghash L A C) := by
    intro a b hab
    have := congrArg (· ^^^ ghash L A C) hab
    simpa [BitVec.xor_assoc] using this
  have hrange : {w : Block | msb τ w.toBits = T} ⊆ Set.range (fun e0 : Block => e0 ^^^ ghash L A C) := by
    intro w _
    exact ⟨w ^^^ ghash L A C, by simp [BitVec.xor_assoc]⟩
  calc {e0 : Block | decValid τ L e0 N A C T = true}.ncard
      ≤ ((fun e0 : Block => e0 ^^^ ghash L A C) ⁻¹' {w : Block | msb τ w.toBits = T}).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = {w : Block | msb τ w.toBits = T}.ncard := Set.ncard_preimage_of_injective_subset_range hinj hrange
    _ = 2 ^ (128 - τ) := card_msb τ hτ T hT

theorem decTest_none (τ : ℕ) (hτ : τ ≤ 128) (L : Block) (h1 : Hist) (N A C T : Bits) (hT : T.length = τ)
    (hd : decDom N A C) (hl : encLookup h1 N = none) :
    freshRun (decTest τ L h1 N A C T) true ≤
      (if initCounter L N ∈ usedPts L h1 then 1 else 0) + ((2 ^ (128 - τ) : ℕ) : ENNReal) / 2 ^ 128 := by
  unfold decTest
  rw [if_pos hd, hl]
  dsimp only
  by_cases hu : initCounter L N ∈ usedPts L h1
  · rw [if_pos hu, if_pos hu, fr_ret_true, if_pos rfl]
    exact le_self_add
  · rw [if_neg hu, if_neg hu, zero_add, fr_query, bind_true]
    simp only [fr_ret_true]
    rw [ev_ind]
    gcongr
    exact fresh_e0_count τ hτ L N A C T hT

theorem two_pow_frac (τ : ℕ) (hτ : τ ≤ 128) :
    (((2 ^ (128 - τ) : ℕ) : ℝ)) / 2 ^ 128 ≤ 1 / 2 ^ τ := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rw [← pow_add, Nat.sub_add_cancel hτ, one_mul]

/-- One tested decryption query, averaged over `L`: eqs. (31), (32), (35). -/
theorem dec_bound (τ : ℕ) (hτ : τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (h1 : Hist) (N A C T : Bits)
    (hg : Good τ q q' σ ℓN ℓA (h1 ++ [(.inr (N, A, C, T), .inr none)])) (hrec : RecOk τ h1) :
    ev randBlock (fun L => freshRun (decTest τ L h1 N A C T) true) ≤
      ENNReal.ofReal ((1 + 2 ^ 22 * ((σ : ℝ) + q)) * (ℓN + 1) / 2 ^ 128 + (ℓA + 1) / 2 ^ τ) := by
  have hX1 : (0 : ℝ) ≤ (1 + 2 ^ 22 * ((σ : ℝ) + q)) * (ℓN + 1) / 2 ^ 128 := by positivity
  by_cases hd : decDom N A C
  · cases hl : encLookup h1 N with
    | some e =>
      have hL : ∀ L, freshRun (decTest τ L h1 N A C T) true =
          if q1Valid τ L N A C T e = true then 1 else 0 := by
        intro L
        unfold decTest
        rw [if_pos hd, hl]
        exact fr_ret_true _
      simp only [hL]
      rw [ev_ind]
      apply frac_le
      have hc := q1_count τ hτ q q' σ ℓN ℓA h1 N A C T e hg hrec hl hd
      have h2 : (({L : Block | q1Valid τ L N A C T e = true}.ncard : ℕ) : ℝ) / 2 ^ 128 ≤
          ((ℓA : ℝ) + 1) / 2 ^ τ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast hc
      linarith
    | none =>
      obtain ⟨hT, _, _, _⟩ := good_dec τ q q' σ ℓN ℓA h1 _ hg
      have hnc := none_count τ q q' σ ℓN ℓA h1 N A C T hg hl hd
      calc ev randBlock (fun L => freshRun (decTest τ L h1 N A C T) true)
          ≤ ev randBlock (fun L => (if initCounter L N ∈ usedPts L h1 then 1 else 0) +
              ((2 ^ (128 - τ) : ℕ) : ENNReal) / 2 ^ 128) :=
            ev_mono _ _ _ fun L => decTest_none τ hτ L h1 N A C T hT hd hl
        _ = (({L : Block | initCounter L N ∈ usedPts L h1}.ncard : ℕ) : ENNReal) / 2 ^ 128 +
              ((2 ^ (128 - τ) : ℕ) : ENNReal) / 2 ^ 128 := by
            rw [ev_add, ev_ind, ev_const]
        _ ≤ ENNReal.ofReal ((1 + 2 ^ 22 * ((σ : ℝ) + q)) * (ℓN + 1) / 2 ^ 128) +
              ENNReal.ofReal (1 / 2 ^ τ) := by
            gcongr
            · apply frac_le
              have h2 : (({L : Block | initCounter L N ∈ usedPts L h1}.ncard : ℕ) : ℝ) ≤
                  (((1 + 2 ^ 22 * (σ + q)) * (ℓN + 1) : ℕ) : ℝ) := by exact_mod_cast hnc
              refine div_le_div_of_nonneg_right (h2.trans (le_of_eq ?_)) (by positivity)
              push_cast; ring
            · exact frac_le _ _ (two_pow_frac τ hτ)
        _ = ENNReal.ofReal ((1 + 2 ^ 22 * ((σ : ℝ) + q)) * (ℓN + 1) / 2 ^ 128 + 1 / 2 ^ τ) :=
            (ENNReal.ofReal_add hX1 (by positivity)).symm
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            have : (1 : ℝ) / 2 ^ τ ≤ ((ℓA : ℝ) + 1) / 2 ^ τ :=
              div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg ℓA : (0 : ℝ) ≤ ℓA)]) (by positivity)
            linarith
  · have hL : ∀ L, freshRun (decTest τ L h1 N A C T) true = 0 := by
      intro L
      unfold decTest
      rw [if_neg hd, fr_ret_true]
      simp
    simp only [hL]
    rw [ev_const]
    simp

/-- Cases (C), (D) and the tag of the `k`-th decryption query: eqs. (31), (32), (35) per query. -/
theorem test_fresh_le (τ : ℕ) (hτ : τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (k : ℕ) (A : AuthAdv) :
    prOne (freshRun (testAdv τ q q' σ ℓN ℓA k A)) ≤
      (1 + 2 ^ 22 * ((σ : ℝ) + q)) * (ℓN + 1) / 2 ^ 128 + (ℓA + 1) / 2 ^ τ := by
  have hb0 : (0 : ℝ) ≤ (1 + 2 ^ 22 * ((σ : ℝ) + q)) * (ℓN + 1) / 2 ^ 128 + (ℓA + 1) / 2 ^ τ := by
    positivity
  have key : freshRun (testAdv τ q q' σ ℓN ℓA k A) true ≤
      ENNReal.ofReal ((1 + 2 ^ 22 * ((σ : ℝ) + q)) * (ℓN + 1) / 2 ^ 128 + (ℓA + 1) / 2 ^ τ) := by
    unfold testAdv
    rw [fr_query, bind_true]
    calc ev randBlock (fun L => freshRun (simK τ q q' σ ℓN ℓA L k A []) true)
        ≤ ev randBlock (fun L => ev (runK τ q q' σ ℓN ℓA k A []) (fun o => wK τ L o)) :=
          ev_mono _ _ _ fun L => test_main τ q q' σ ℓN ℓA L A k []
      _ = ev (runK τ q q' σ ℓN ℓA k A []) (fun o => ev randBlock (fun L => wK τ L o)) :=
          ev_comm _ _ _
      _ ≤ _ := by
          apply ev_le_of
          intro o ho
          cases o with
          | none =>
            simp only [wK]
            rw [ev_const]
            simp
          | some p =>
            obtain ⟨hg, hr⟩ := runK_inv τ hτ q q' σ ℓN ℓA A k [] (good_nil τ q q' σ ℓN ℓA)
              (recOk_nil τ) (some p) ho p rfl
            simp only [wK]
            exact dec_bound τ hτ q q' σ ℓN ℓA p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hg hr
  unfold prOne
  exact ENNReal.toReal_le_of_le_ofReal hb0 key

end IOM.T2V.PartF
end

section
set_option maxRecDepth 100000
open scoped Classical
namespace IOM.T2V
open IOM
alias test_fresh_le := IOM.T2V.PartF.test_fresh_le

/-! ## Assembly -/
theorem theorem_2_v2_dev (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv)
    (hA : AuthResources τ q q' σ ℓN ℓA A) :
    advAuth τ randPerm A ≤
      0.5 * (σ + q + q' + 1) ^ 2 / 2 ^ 128 + 2 ^ 22 * (q + q' + 1) * (σ + q) * (ℓN + 1) / 2 ^ 128 +
        q' * (ℓN + 1) / 2 ^ 128 + q' * (ℓA + 1) / 2 ^ τ := by
  have h1 := advAuth_le_sim τ q q' σ ℓN ℓA A hA
  have h2 := switching_lemma 128 (by norm_num) (1 + σ + q + q') (simAdv τ q q' σ ℓN ℓA A)
    (sim_queries_le τ q q' σ ℓN ℓA A)
  have h4 := abs_le.mp h2
  have h5 : prOne ((PMF.uniformOfFintype (BitVec 128 → BitVec 128)).bind fun ρ =>
      (simAdv τ q q' σ ℓN ℓA A).run fun x => PMF.pure (ρ x)) =
      prOne (rfRun (simAdv τ q q' σ ℓN ℓA A)) := rfl
  rw [h5] at h4
  have h6 : ((1 + σ + q + q' : ℕ) : ℝ) * (((1 + σ + q + q' : ℕ) : ℝ) - 1) / 2 ^ (128 + 1) ≤
      0.5 * (σ + q + q' + 1) ^ 2 / 2 ^ 128 := by
    push_cast
    have hp : (0 : ℝ) < 2 ^ 128 := by positivity
    rw [div_le_div_iff₀ (by positivity) hp]
    have : (0 : ℝ) ≤ (σ : ℝ) + q + q' := by positivity
    nlinarith [this, sq_nonneg ((σ : ℝ) + q + q')]
  have h7 := rf_decomp τ hτ.2 q q' σ ℓN ℓA A
  rw [rfRun_eq_freshRun _ (badAdv_noRepeat τ q q' σ ℓN ℓA A)] at h7
  rw [Finset.sum_congr rfl (fun k _ => by rw [rfRun_eq_freshRun _ (testAdv_noRepeat τ q q' σ ℓN ℓA k A)])] at h7
  have h8 := bad_fresh_le τ hτ.2 q q' σ ℓN ℓA A
  have h9 : ∑ k ∈ Finset.range q', prOne (freshRun (testAdv τ q q' σ ℓN ℓA k A)) ≤
      q' * ((1 + 2 ^ 22 * ((σ : ℝ) + q)) * (ℓN + 1) / 2 ^ 128 + (ℓA + 1) / 2 ^ τ) := by
    calc ∑ k ∈ Finset.range q', prOne (freshRun (testAdv τ q q' σ ℓN ℓA k A))
        ≤ ∑ _k ∈ Finset.range q', ((1 + 2 ^ 22 * ((σ : ℝ) + q)) * (ℓN + 1) / 2 ^ 128 + (ℓA + 1) / 2 ^ τ) :=
          Finset.sum_le_sum fun k _ => test_fresh_le τ hτ.2 q q' σ ℓN ℓA k A
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- arithmetic: 1 + 2^22 (q - 1) + 2^22 q' ≤ 2^22 (q + q' + 1)
  have hq1 : ((q - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.sub_le q 1
  have hσq : (0 : ℝ) ≤ (σ + q) * (ℓN + 1) := by positivity
  have hkey : ((σ + q) * (ℓN + 1) + 2 ^ 22 * ((q - 1 : ℕ) : ℝ) * (σ + q) * (ℓN + 1)) / 2 ^ 128 +
      q' * ((1 + 2 ^ 22 * ((σ : ℝ) + q)) * (ℓN + 1) / 2 ^ 128 + (ℓA + 1) / 2 ^ τ) ≤
      2 ^ 22 * (q + q' + 1) * (σ + q) * (ℓN + 1) / 2 ^ 128 +
        q' * (ℓN + 1) / 2 ^ 128 + q' * (ℓA + 1) / 2 ^ τ := by
    have e : q' * ((1 + 2 ^ 22 * ((σ : ℝ) + q)) * (ℓN + 1) / 2 ^ 128 + (ℓA + 1) / 2 ^ τ) =
        (q' * (ℓN + 1) + 2 ^ 22 * q' * ((σ : ℝ) + q) * (ℓN + 1)) / 2 ^ 128 + q' * (ℓA + 1) / 2 ^ τ := by
      ring
    rw [e]
    have hp : (0 : ℝ) < 2 ^ 128 := by positivity
    have : (σ + q) * (ℓN + 1) + 2 ^ 22 * ((q - 1 : ℕ) : ℝ) * (σ + q) * (ℓN + 1) +
        (q' * (ℓN + 1) + 2 ^ 22 * q' * ((σ : ℝ) + q) * (ℓN + 1)) ≤
        2 ^ 22 * (q + q' + 1) * (σ + q) * (ℓN + 1) + q' * (ℓN + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right hq1 hσq]
    have := div_le_div_of_nonneg_right this hp.le
    rw [add_div, add_div] at this
    rw [add_div] at this
    linarith
  linarith [h4.1, h4.2]

end IOM.T2V
end

section
set_option maxRecDepth 100000
open scoped Classical
open IOM
open IOM.T2V
open IOM
theorem solution (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv)
    (hA : AuthResources τ q q' σ ℓN ℓA A) :
    advAuth τ randPerm A ≤
      0.5 * (σ + q + q' + 1) ^ 2 / 2 ^ 128 + 2 ^ 22 * (q + q' + 1) * (σ + q) * (ℓN + 1) / 2 ^ 128 +
        q' * (ℓN + 1) / 2 ^ 128 + q' * (ℓA + 1) / 2 ^ τ := by
  exact IOM.T2V.theorem_2_v2_dev τ hτ q q' σ ℓN ℓA A hA
end

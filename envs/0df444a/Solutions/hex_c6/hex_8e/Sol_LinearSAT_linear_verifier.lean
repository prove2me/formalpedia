-- Prove2me | solution 1 for LinearSAT.linear_verifier
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-19T15:00:13.998342+00:00
-- url     : https://prove2.me/submissions/39385fae-0109-4908-9b4f-e5fd429b6854

import Definitions.hex_80.hex_38.Def_LinearSAT_Search
import Mathlib

namespace LinearSATVer

open AtlasA AtlasA.RAM LinearSAT

/-!
Standalone proof of `LinearSAT.linear_verifier`:
  `Check ∈ DTIME (fun n => n) ∧ ∀ x : Bits, SAT x ↔ ∃ y : Bits, y.length ≤ x.length ∧ Check (pair x y)`.

Architecture:
1. Binary encoding round-trip (`bin_unsigned_eq`, `bin_inj`), `pair` injectivity, and the exact
   certificate characterization (`sat_iff_exists_check`).
2. Abstract linear-time stack+environment evaluator (`evalRun`, `splitPair`, `evalCheck`) proved
   sound and complete for `Check` (`evalCheck_iff_Check`).
3. A 168-instruction deterministic word-RAM program (`verProg`, `factor = 5`, obeying
   `restricted false false false false false`) that:
   - unpacks all `N` bits of `z` into `mem[0 .. N-1]`,
   - parses `pair x y = 1^L 0 x y` in `mem[0 .. N-1]`,
   - simulates `evalRun` using an operator stack in `mem[N .. 2*N-1]` and a dynamic binary trie
     in `mem[4*N + 4 .. 8*N + 11]` (4 words per node, indexed via `<< 2`),
   halting within `100 * (N + 1)` instructions with verdict `evalCheck z`.
-/

/-! ### Part 1: Binary encoding, `pair` injectivity, and certificate characterization -/

private lemma unsigned_append (xs ys : Bits) :
    unsigned (xs ++ ys) = unsigned xs * 2 ^ ys.length + unsigned ys := by
  have hgen : ∀ (a : Nat) (zs : Bits),
      zs.foldl (fun z b => 2 * z + b.toNat) a = a * 2 ^ zs.length + unsigned zs := by
    intro a zs
    induction zs generalizing a with
    | nil => simp [unsigned]
    | cons b bs ih =>
      simp only [List.foldl_cons, List.length_cons, unsigned]
      rw [ih (2 * a + b.toNat), ih (2 * 0 + b.toNat)]
      ring
  unfold unsigned
  rw [List.foldl_append]
  exact hgen (unsigned xs) ys

private lemma unsigned_lt_two_pow (xs : Bits) : unsigned xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [unsigned]
  | cons b bs ih =>
    have h1 : unsigned (b :: bs) = b.toNat * 2 ^ bs.length + unsigned bs := by
      have := unsigned_append [b] bs
      simpa [unsigned] using this
    rw [h1, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma unsigned_testBit (xs : Bits) (j : Nat) (hj : j < xs.length) :
    (unsigned xs).testBit j = xs[xs.length - 1 - j]'(by omega) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    have h1 : unsigned (b :: bs) = b.toNat * 2 ^ bs.length + unsigned bs := by
      have := unsigned_append [b] bs
      simpa [unsigned] using this
    rw [h1]
    have hlt := unsigned_lt_two_pow bs
    by_cases hjb : j < bs.length
    · have hbit : (b.toNat * 2 ^ bs.length + unsigned bs).testBit j = (unsigned bs).testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ bs.length = 2 ^ j * 2 ^ (bs.length - j) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjb)]
        have h2 : 2 ∣ 2 ^ (bs.length - j) := dvd_pow_self 2 (by omega)
        rcases h2 with ⟨t, ht⟩
        have hdiv : (b.toNat * 2 ^ bs.length + unsigned bs) / 2 ^ j =
            b.toNat * (2 * t) + unsigned bs / 2 ^ j := by
          rw [hpow, ht, ← mul_assoc,
              show b.toNat * 2 ^ j * (2 * t) = 2 ^ j * (b.toNat * (2 * t)) by ring]
          rw [Nat.mul_add_div (Nat.two_pow_pos j)]
        rw [hdiv]
        have hmod : (b.toNat * (2 * t) + unsigned bs / 2 ^ j) % 2 = (unsigned bs / 2 ^ j) % 2 := by
          rw [show b.toNat * (2 * t) = 2 * (b.toNat * t) by ring, Nat.mul_add_mod]
        rw [hmod]
      rw [hbit, ih j hjb]
      have hidx : (b :: bs).length - 1 - j = (bs.length - 1 - j) + 1 := by simp; omega
      simp only [hidx, List.getElem_cons_succ]
    · have hjeq : j = bs.length := by simp at hj; omega
      subst hjeq
      have hdiv : (b.toNat * 2 ^ bs.length + unsigned bs) / 2 ^ bs.length = b.toNat := by
        rw [show b.toNat * 2 ^ bs.length = 2 ^ bs.length * b.toNat by ring,
            Nat.mul_add_div (Nat.two_pow_pos bs.length), Nat.div_eq_of_lt hlt, add_zero]
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
      have hidx : (b :: bs).length - 1 - bs.length = 0 := by simp
      simp only [hidx, List.getElem_cons_zero]
      cases b <;> decide

private lemma bin_length_pos (k : Nat) : 1 ≤ (bin k).length := by
  unfold bin; simp

private lemma bin_head_true {k : Nat} (hk : 2 ≤ k) : (bin k).head? = some true := by
  unfold bin
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.head?_cons]
  congr 1
  exact Nat.testBit_log2 (by omega)

private lemma bin_canonical (k : Nat) : (bin k).length = 1 ∨ (bin k).head? = some true := by
  by_cases h : k < 2
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> left <;> decide
  · exact Or.inr (bin_head_true (by omega))

private lemma bin_unsigned_eq {bs : Bits} (hlen : 1 ≤ bs.length)
    (hcanon : bs.length = 1 ∨ bs.head? = some true) :
    bin (unsigned bs) = bs := by
  rcases hcanon with h1 | hhd
  · rcases bs with _ | ⟨b, tl⟩
    · simp at h1
    · have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using h1)
      subst htl
      cases b <;> decide
  · rcases bs with _ | ⟨b, tl⟩
    · simp at hhd
    · simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      have hu : unsigned (true :: tl) = 2 ^ tl.length + unsigned tl := by
        have := unsigned_append [true] tl
        simpa [unsigned] using this
      have hlt := unsigned_lt_two_pow tl
      have hge : 2 ^ tl.length ≤ unsigned (true :: tl) := by omega
      have hlt2 : unsigned (true :: tl) < 2 ^ (tl.length + 1) := by rw [pow_succ']; omega
      have hlog : (unsigned (true :: tl)).log2 = tl.length := by
        have hne : unsigned (true :: tl) ≠ 0 := by
          have : 0 < 2 ^ tl.length := by positivity
          omega
        have h1 := (Nat.le_log2 hne).mpr hge
        have h2 := (Nat.log2_lt hne).mpr hlt2
        omega
      unfold bin
      rw [hlog]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hilt : i < tl.length + 1 := by simp at hi2; omega
        rw [List.getElem_map, List.getElem_reverse]
        simp only [List.length_range, List.getElem_range]
        rw [unsigned_testBit (true :: tl) (tl.length + 1 - 1 - i) (by simp)]
        congr 1
        simp only [List.length_cons]
        omega

private lemma unsigned_bin (k : Nat) : unsigned (bin k) = k := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < (bin k).length
  · rw [unsigned_testBit (bin k) j hj]
    unfold bin
    rw [List.getElem_map, List.getElem_reverse]
    simp only [List.length_range, List.getElem_range]
    congr 1
    simp only [bin, List.length_map, List.length_reverse, List.length_range] at hj ⊢
    omega
  · have hlt_u : unsigned (bin k) < 2 ^ j := by
      have h1 := unsigned_lt_two_pow (bin k)
      have h2 : 2 ^ (bin k).length ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlt_k : k < 2 ^ j := by
      have hlen : (bin k).length = k.log2 + 1 := by unfold bin; simp
      by_cases hk0 : k = 0
      · subst hk0; exact Nat.two_pow_pos j
      · have h1 : k < 2 ^ (k.log2 + 1) := (Nat.log2_lt hk0).mp (Nat.lt_succ_self _)
        have h2 : 2 ^ (k.log2 + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    rw [Nat.testBit_eq_false_of_lt hlt_u, Nat.testBit_eq_false_of_lt hlt_k]

private lemma bin_inj {a b : Nat} (h : bin a = bin b) : a = b := by
  have := congr_arg unsigned h
  rwa [unsigned_bin, unsigned_bin] at this

private lemma replicate_true_false_inj :
    ∀ {m n : Nat} {a b : Bits},
      List.replicate m true ++ false :: a = List.replicate n true ++ false :: b →
      m = n ∧ a = b
  | 0, 0, _, _, h => by simpa using h
  | 0, _ + 1, _, _, h => by simp [List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  | m + 1, n + 1, a, b, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hmn, hab⟩ := replicate_true_false_inj h
    exact ⟨by omega, hab⟩

private lemma pair_inj {x1 y1 x2 y2 : Bits} (h : pair x1 y1 = pair x2 y2) :
    x1 = x2 ∧ y1 = y2 := by
  unfold pair pack at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hlen, hrest⟩ := replicate_true_false_inj h
  exact List.append_inj hrest hlen

private lemma bf_vars_length_le_enc_length (f : BF) : f.vars.length ≤ f.enc.length := by
  induction f with
  | var i => simp [BF.vars, BF.enc, codeNat, pack]; omega
  | const b => simp [BF.vars, BF.enc]
  | neg p ih => simp [BF.vars, BF.enc]; omega
  | both p q ihp ihq => simp [BF.vars, BF.enc]; omega
  | either p q ihp ihq => simp [BF.vars, BF.enc]; omega

private lemma sat_iff_exists_check (x : Bits) :
    SAT x ↔ ∃ y : Bits, y.length ≤ x.length ∧ Check (pair x y) := by
  constructor
  · rintro ⟨f, rfl, v, hv⟩
    refine ⟨f.vars.map v, ?_, f, v, rfl, hv⟩
    rw [List.length_map]
    exact bf_vars_length_le_enc_length f
  · rintro ⟨y, _, f, v, hpair, hv⟩
    obtain ⟨hx, _⟩ := pair_inj hpair
    exact ⟨f, hx, v, hv⟩

/-! ### Part 2: Abstract stack+environment verifier and equivalence with `Check` -/

private inductive Op where
  | neg
  | bothL
  | eitherL
  | bothR (a : Bool)
  | eitherR (a : Bool)
  deriving DecidableEq

private def Op.code : Op → Nat
  | .neg => 0
  | .bothL => 1
  | .eitherL => 2
  | .bothR false => 3
  | .bothR true => 4
  | .eitherR false => 5
  | .eitherR true => 6

private def Op.weight : Op → Nat
  | .neg => 1
  | .bothL => 3
  | .eitherL => 3
  | .bothR _ => 1
  | .eitherR _ => 1

private def stackWeight (stk : List Op) : Nat :=
  (stk.map Op.weight).sum

private lemma stackWeight_cons (op : Op) (stk : List Op) :
    stackWeight (op :: stk) = op.weight + stackWeight stk := rfl

private inductive Mode where
  | parse
  | reduce (val : Bool)
  deriving DecidableEq

private def Mode.weight : Mode → Nat
  | .parse => 1
  | .reduce _ => 0

private def takeOnes : Bits → Nat × Bits
  | true :: rest =>
    let (k, tl) := takeOnes rest
    (k + 1, tl)
  | xs => (0, xs)

private lemma takeOnes_spec : ∀ (xs : Bits),
    let (k, tl) := takeOnes xs
    xs = List.replicate k true ++ tl ∧ (tl = [] ∨ tl.head? = some false)
  | [] => ⟨rfl, Or.inl rfl⟩
  | false :: rest => ⟨rfl, Or.inr rfl⟩
  | true :: rest => by
    have ih := takeOnes_spec rest
    rcases h : takeOnes rest with ⟨k, tl⟩
    rw [h] at ih
    simp only [takeOnes, h, List.replicate_succ, List.cons_append]
    exact ⟨congrArg (true :: ·) ih.1, ih.2⟩

private lemma takeOnes_replicate (k : Nat) (rest : Bits) :
    takeOnes (List.replicate k true ++ false :: rest) = (k, false :: rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, takeOnes, ih]

private def parseCodeNat (xs : Bits) : Option (Bits × Bits) :=
  match takeOnes xs with
  | (k, false :: rest) =>
    if 1 ≤ k ∧ k ≤ rest.length then
      let bs := rest.take k
      if k = 1 ∨ bs.head? = some true then
        some (bs, rest.drop k)
      else none
    else none
  | _ => none

private lemma parseCodeNat_codeNat (i : Nat) (rest : Bits) :
    parseCodeNat (codeNat i ++ rest) = some (bin i, rest) := by
  unfold parseCodeNat codeNat pack
  rw [List.append_assoc, List.cons_append, takeOnes_replicate]
  have hpos := bin_length_pos i
  have hcan := bin_canonical i
  have hle : (bin i).length ≤ (bin i ++ rest).length := by simp
  dsimp only; rw [if_pos ⟨hpos, hle⟩]
  have htake : (bin i ++ rest).take (bin i).length = bin i := List.take_left
  have hdrop : (bin i ++ rest).drop (bin i).length = rest := List.drop_left
  rw [htake, hdrop, if_pos hcan]

private lemma parseCodeNat_some {xs bs rest : Bits} (h : parseCodeNat xs = some (bs, rest)) :
    1 ≤ bs.length ∧ (bs.length = 1 ∨ bs.head? = some true) ∧
      xs = codeNat (unsigned bs) ++ rest ∧ rest.length + 2 ≤ xs.length := by
  unfold parseCodeNat at h
  have hspec := takeOnes_spec xs
  rcases hto : takeOnes xs with ⟨k, tl⟩
  rw [hto] at h hspec
  rcases tl with _ | ⟨b, tl'⟩
  · simp at h
  · cases b
    · simp only at h
      split_ifs at h with h1 h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hlen : (tl'.take k).length = k := List.length_take_of_le h1.2
      have hcan : (tl'.take k).length = 1 ∨ (tl'.take k).head? = some true := by
        rw [hlen]; exact h2
      have hbin : bin (unsigned (tl'.take k)) = tl'.take k :=
        bin_unsigned_eq (by omega) hcan
      have hxs : xs = codeNat (unsigned (tl'.take k)) ++ tl'.drop k := by
        unfold codeNat pack
        rw [hbin, hlen, hspec.1, List.append_assoc, List.cons_append, List.take_append_drop]
      have hlen_xs : xs.length = k + 1 + tl'.length := by
        rw [hspec.1]; simp; omega
      have hlen_drop : (tl'.drop k).length = tl'.length - k := List.length_drop
      exact ⟨by omega, hcan, hxs, by omega⟩
    · simp at h

private def evalMeasure (mode : Mode) (xs : Bits) (stk : List Op) : Nat :=
  3 * xs.length + stackWeight stk + mode.weight

private def evalRun (mode : Mode) (xs ys : Bits) (stk : List Op) (env : Bits → Option Bool) : Bool :=
  match mode with
  | .parse =>
    match xs with
    | true :: false :: false :: rest =>
      match hpc : parseCodeNat rest with
      | some (bs, rest') =>
        match ys with
        | yb :: ys' =>
          match env bs with
          | none => evalRun (.reduce yb) rest' ys' stk (Function.update env bs (some yb))
          | some old =>
            if old = yb then evalRun (.reduce yb) rest' ys' stk env else false
        | [] => false
      | none => false
    | true :: false :: true :: b :: rest =>
      evalRun (.reduce b) rest ys stk env
    | true :: true :: false :: true :: false :: rest =>
      evalRun .parse rest ys (.neg :: stk) env
    | true :: true :: false :: true :: true :: rest =>
      evalRun .parse rest ys (.bothL :: stk) env
    | true :: true :: true :: false :: true :: false :: false :: rest =>
      evalRun .parse rest ys (.eitherL :: stk) env
    | _ => false
  | .reduce val =>
    match stk with
    | [] => xs.isEmpty && ys.isEmpty && val
    | .neg :: stk' => evalRun (.reduce (!val)) xs ys stk' env
    | .bothL :: stk' => evalRun .parse xs ys (.bothR val :: stk') env
    | .eitherL :: stk' => evalRun .parse xs ys (.eitherR val :: stk') env
    | .bothR a :: stk' => evalRun (.reduce (a && val)) xs ys stk' env
    | .eitherR a :: stk' => evalRun (.reduce (a || val)) xs ys stk' env
termination_by evalMeasure mode xs stk
decreasing_by
  all_goals
    simp only [evalMeasure, stackWeight_cons, Mode.weight, Op.weight, List.length_cons]
    try (have := (parseCodeNat_some hpc).2.2.2; omega)
    try omega

private lemma evalRun_parse_var (rest ys : Bits) (stk : List Op) (env : Bits → Option Bool) :
    evalRun .parse (true :: false :: false :: rest) ys stk env =
      match parseCodeNat rest with
      | some (bs, rest') =>
        match ys with
        | yb :: ys' =>
          match env bs with
          | none => evalRun (.reduce yb) rest' ys' stk (Function.update env bs (some yb))
          | some old => if old = yb then evalRun (.reduce yb) rest' ys' stk env else false
        | [] => false
      | none => false := by
  rw [evalRun]; split <;> simp [*]

private def splitPair (z : Bits) : Option (Bits × Bits) :=
  match takeOnes z with
  | (L, false :: rest) =>
    if L ≤ rest.length then some (rest.take L, rest.drop L) else none
  | _ => none

private lemma splitPair_iff (z x y : Bits) :
    splitPair z = some (x, y) ↔ z = pair x y := by
  constructor
  · intro h
    unfold splitPair at h
    have hspec := takeOnes_spec z
    rcases hto : takeOnes z with ⟨L, tl⟩
    rw [hto] at h hspec
    rcases tl with _ | ⟨b, tl'⟩
    · simp at h
    · cases b
      · simp only at h
        split_ifs at h with hle
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        unfold pair pack
        rw [List.length_take_of_le hle, hspec.1, List.append_assoc, List.cons_append, List.take_append_drop]
      · simp at h
  · rintro rfl
    unfold splitPair pair pack
    rw [List.append_assoc, List.cons_append, takeOnes_replicate]
    dsimp only
    have hle : x.length ≤ (x ++ y).length := by simp
    rw [if_pos hle, List.take_left, List.drop_left]

private def evalCheck (z : Bits) : Bool :=
  match splitPair z with
  | some (x, y) => evalRun .parse x y [] (fun _ => none)
  | none => false

private def envCompat (env : Bits → Option Bool) (v : Nat → Bool) : Prop :=
  ∀ bs b, env bs = some b → 1 ≤ bs.length ∧ (bs.length = 1 ∨ bs.head? = some true) ∧ v (unsigned bs) = b

private def envExtends (e1 e2 : Bits → Option Bool) : Prop :=
  ∀ bs b, e1 bs = some b → e2 bs = some b

private lemma evalRun_enc (f : BF) (v : Nat → Bool) :
    ∀ (restX restY : Bits) (stk : List Op) (env : Bits → Option Bool),
      envCompat env v →
      ∃ env', envExtends env env' ∧ envCompat env' v ∧
        evalRun .parse (f.enc ++ restX) (f.vars.map v ++ restY) stk env =
          evalRun (.reduce (f.val v)) restX restY stk env' := by
  induction f with
  | var i =>
    intro restX restY stk env hcomp
    have h0 : codeNat 0 = [true, false, false] := by decide
    simp only [BF.enc, h0, List.append_assoc, List.cons_append, List.nil_append, BF.vars, List.map_cons,
               List.map_nil, BF.val]
    rw [evalRun_parse_var, parseCodeNat_codeNat]; dsimp only
    cases he : env (bin i) with
    | none =>
      refine ⟨Function.update env (bin i) (some (v i)), ?_, ?_, rfl⟩
      · intro bs b hbs
        by_cases hbi : bs = bin i
        · subst hbi; rw [he] at hbs; cases hbs
        · simp [Function.update, hbi, hbs]
      · intro bs b hbs
        by_cases hbi : bs = bin i
        · subst hbi
          simp only [Function.update_self, Option.some.injEq] at hbs
          subst hbs
          exact ⟨bin_length_pos i, bin_canonical i, by rw [unsigned_bin]⟩
        · simp only [Function.update_of_ne hbi] at hbs
          exact hcomp bs b hbs
    | some old =>
      have hold : v (unsigned (bin i)) = old := (hcomp (bin i) old he).2.2
      rw [unsigned_bin] at hold
      refine ⟨env, fun _ _ h => h, hcomp, ?_⟩
      simp [hold]
  | const b =>
    intro restX restY stk env hcomp
    have h1 : codeNat 1 = [true, false, true] := by decide
    simp only [BF.enc, h1, List.cons_append, List.nil_append, BF.vars, List.map_nil, BF.val]
    refine ⟨env, fun _ _ h => h, hcomp, ?_⟩
    rw [evalRun]
  | neg p ih =>
    intro restX restY stk env hcomp
    have h2 : codeNat 2 = [true, true, false, true, false] := by decide
    simp only [BF.enc, h2, List.cons_append, List.nil_append, BF.vars, BF.val]
    rw [evalRun]
    obtain ⟨env', hext, hcomp', hrun⟩ := ih restX restY (.neg :: stk) env hcomp
    refine ⟨env', hext, hcomp', ?_⟩
    rw [hrun, evalRun]
  | both p q ihp ihq =>
    intro restX restY stk env hcomp
    have h3 : codeNat 3 = [true, true, false, true, true] := by decide
    simp only [BF.enc, h3, List.append_assoc, List.cons_append, List.nil_append, BF.vars, List.map_append, BF.val]
    rw [evalRun]
    obtain ⟨env1, hext1, hcomp1, hrun1⟩ := ihp (q.enc ++ restX) (q.vars.map v ++ restY) (.bothL :: stk) env hcomp
    rw [hrun1, evalRun]
    obtain ⟨env2, hext2, hcomp2, hrun2⟩ := ihq restX restY (.bothR (p.val v) :: stk) env1 hcomp1
    rw [hrun2, evalRun]
    exact ⟨env2, fun bs b h => hext2 bs b (hext1 bs b h), hcomp2, rfl⟩
  | either p q ihp ihq =>
    intro restX restY stk env hcomp
    have h4 : codeNat 4 = [true, true, true, false, true, false, false] := by decide
    simp only [BF.enc, h4, List.append_assoc, List.cons_append, List.nil_append, BF.vars, List.map_append, BF.val]
    rw [evalRun]
    obtain ⟨env1, hext1, hcomp1, hrun1⟩ := ihp (q.enc ++ restX) (q.vars.map v ++ restY) (.eitherL :: stk) env hcomp
    rw [hrun1, evalRun]
    obtain ⟨env2, hext2, hcomp2, hrun2⟩ := ihq restX restY (.eitherR (p.val v) :: stk) env1 hcomp1
    rw [hrun2, evalRun]
    exact ⟨env2, fun bs b h => hext2 bs b (hext1 bs b h), hcomp2, rfl⟩

private lemma bf_val_congr {f : BF} {v1 v2 : Nat → Bool}
    (h : ∀ i ∈ f.vars, v1 i = v2 i) : f.val v1 = f.val v2 := by
  induction f with
  | var i => exact h i (by simp [BF.vars])
  | const b => rfl
  | neg p ih => simp only [BF.val]; congr 1; exact ih (fun i hi => h i hi)
  | both p q ihp ihq =>
    simp only [BF.val]
    rw [ihp (fun i hi => h i (by simp [BF.vars, hi])),
        ihq (fun i hi => h i (by simp [BF.vars, hi]))]
  | either p q ihp ihq =>
    simp only [BF.val]
    rw [ihp (fun i hi => h i (by simp [BF.vars, hi])),
        ihq (fun i hi => h i (by simp [BF.vars, hi]))]

private def envCanon (env : Bits → Option Bool) : Prop :=
  ∀ bs b, env bs = some b → 1 ≤ bs.length ∧ (bs.length = 1 ∨ bs.head? = some true)

private lemma envCanon_compat {env : Bits → Option Bool} (h : envCanon env) :
    envCompat env (fun i => (env (bin i)).getD false) := by
  intro bs b hbs
  obtain ⟨hlen, hcan⟩ := h bs b hbs
  refine ⟨hlen, hcan, ?_⟩
  dsimp only; rw [bin_unsigned_eq hlen hcan, hbs]; rfl

private lemma evalRun_sound :
    ∀ (n : Nat) (xs ys : Bits) (stk : List Op) (env : Bits → Option Bool),
      xs.length ≤ n →
      envCanon env →
      evalRun .parse xs ys stk env = true →
      ∃ (f : BF) (restX restY : Bits) (env' : Bits → Option Bool),
        xs = f.enc ++ restX ∧
        envCanon env' ∧
        envExtends env env' ∧
        (∀ i ∈ f.vars, (env' (bin i)).isSome) ∧
        (∀ v, envCompat env' v →
          ys = f.vars.map v ++ restY ∧
          evalRun (.reduce (f.val v)) restX restY stk env' = true) := by
  intro n
  induction n with
  | zero =>
    intro xs ys stk env hle _ h
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [evalRun] at h
  | succ n ih =>
    intro xs ys stk env hle hcan h
    match xs with
    | true :: false :: false :: rest =>
      rw [evalRun_parse_var] at h
      cases hpc : parseCodeNat rest with
      | none => simp [hpc] at h
      | some p =>
        rcases p with ⟨bs, rest'⟩
        simp only [hpc] at h
        obtain ⟨hblen, hbcan, hrest_eq, _⟩ := parseCodeNat_some hpc
        cases ys with
        | nil => simp at h
        | cons yb ys' =>
          simp only at h
          have h0 : codeNat 0 = [true, false, false] := by decide
          have hbin_u : bin (unsigned bs) = bs := bin_unsigned_eq hblen hbcan
          cases he : env bs with
          | none =>
            simp only [he] at h
            let env' := Function.update env bs (some yb)
            refine ⟨BF.var (unsigned bs), rest', ys', env', ?_, ?_, ?_, ?_, ?_⟩
            · simp only [BF.enc, h0, List.append_assoc, List.cons_append, List.nil_append, hrest_eq]
            · intro k b hk
              by_cases hkb : k = bs
              · subst hkb; exact ⟨hblen, hbcan⟩
              · simp only [env', Function.update_of_ne hkb] at hk
                exact hcan k b hk
            · intro k b hk
              by_cases hkb : k = bs
              · subst hkb; rw [he] at hk; cases hk
              · simp [env', Function.update, hkb, hk]
            · intro i hi
              simp only [BF.vars, List.mem_singleton] at hi
              subst hi
              simp [env', hbin_u]
            · intro v hcomp
              have hvi : v (unsigned bs) = yb := (hcomp bs yb (by simp [env'])).2.2
              exact ⟨by simp [BF.vars, hvi], by simpa [BF.val, hvi] using h⟩
          | some old =>
            simp only [he] at h
            split_ifs at h with hold
            subst hold
            refine ⟨BF.var (unsigned bs), rest', ys', env, ?_, hcan, fun _ _ hk => hk, ?_, ?_⟩
            · simp only [BF.enc, h0, List.append_assoc, List.cons_append, List.nil_append, hrest_eq]
            · intro i hi
              simp only [BF.vars, List.mem_singleton] at hi
              subst hi
              simp [hbin_u, he]
            · intro v hcomp
              have hvi : v (unsigned bs) = old := (hcomp bs old he).2.2
              exact ⟨by simp [BF.vars, hvi], by simpa [BF.val, hvi] using h⟩
    | true :: false :: true :: b :: rest =>
      rw [evalRun] at h
      have h1 : codeNat 1 = [true, false, true] := by decide
      refine ⟨BF.const b, rest, ys, env, ?_, hcan, fun _ _ hk => hk, by simp [BF.vars], ?_⟩
      · simp only [BF.enc, h1, List.cons_append, List.nil_append]
      · intro v _
        exact ⟨by simp [BF.vars], by simpa [BF.val] using h⟩
    | true :: true :: false :: true :: false :: rest =>
      rw [evalRun] at h
      have hlen_r : rest.length ≤ n := by simp at hle; omega
      obtain ⟨p, restX, restY, env', hrx, hcan', hext, hvars, hcont⟩ := ih rest ys (.neg :: stk) env hlen_r hcan h
      have h2 : codeNat 2 = [true, true, false, true, false] := by decide
      refine ⟨BF.neg p, restX, restY, env', ?_, hcan', hext, hvars, ?_⟩
      · simp only [BF.enc, h2, List.cons_append, List.nil_append, hrx]
      · intro v hcomp
        obtain ⟨hys, hrun⟩ := hcont v hcomp
        rw [evalRun] at hrun
        exact ⟨hys, by simpa [BF.val] using hrun⟩
    | true :: true :: false :: true :: true :: rest =>
      rw [evalRun] at h
      have hlen_r : rest.length ≤ n := by simp at hle; omega
      obtain ⟨p, restX1, restY1, env1, hrx1, hcan1, hext1, hvars1, hcont1⟩ :=
        ih rest ys (.bothL :: stk) env hlen_r hcan h
      have hlen_r1 : restX1.length ≤ n := by
        have : rest.length = p.enc.length + restX1.length := by rw [hrx1, List.length_append]
        omega
      let v1 : Nat → Bool := fun i => (env1 (bin i)).getD false
      obtain ⟨hys1, hrun1⟩ := hcont1 v1 (envCanon_compat hcan1)
      rw [evalRun] at hrun1
      obtain ⟨q, restX2, restY2, env2, hrx2, hcan2, hext2, hvars2, hcont2⟩ :=
        ih restX1 restY1 (.bothR (p.val v1) :: stk) env1 hlen_r1 hcan1 hrun1
      have h3 : codeNat 3 = [true, true, false, true, true] := by decide
      refine ⟨BF.both p q, restX2, restY2, env2, ?_, hcan2,
              fun bs b hbs => hext2 bs b (hext1 bs b hbs), ?_, ?_⟩
      · simp only [BF.enc, h3, List.append_assoc, List.cons_append, List.nil_append, hrx1, hrx2]
      · intro i hi
        simp only [BF.vars, List.mem_append] at hi
        rcases hi with hip | hiq
        · rcases Option.isSome_iff_exists.mp (hvars1 i hip) with ⟨b, hb⟩
          rw [hext2 (bin i) b hb]; rfl
        · exact hvars2 i hiq
      · intro v hcomp2
        have hcomp1 : envCompat env1 v := fun bs b hbs => hcomp2 bs b (hext2 bs b hbs)
        have hagree : ∀ i ∈ p.vars, v i = v1 i := by
          intro i hi
          rcases Option.isSome_iff_exists.mp (hvars1 i hi) with ⟨b, hb⟩
          have hv := (hcomp1 (bin i) b hb).2.2
          rw [unsigned_bin] at hv
          simp [v1, hb, hv]
        have hpval : p.val v = p.val v1 := bf_val_congr hagree
        have hpvars : p.vars.map v = p.vars.map v1 := List.map_congr_left hagree
        obtain ⟨hys2, hrun2⟩ := hcont2 v hcomp2
        rw [evalRun] at hrun2
        refine ⟨?_, ?_⟩
        · simp only [BF.vars, List.map_append, hpvars, hys1, hys2, List.append_assoc]
        · simpa [BF.val, hpval] using hrun2
    | true :: true :: true :: false :: true :: false :: false :: rest =>
      rw [evalRun] at h
      have hlen_r : rest.length ≤ n := by simp at hle; omega
      obtain ⟨p, restX1, restY1, env1, hrx1, hcan1, hext1, hvars1, hcont1⟩ :=
        ih rest ys (.eitherL :: stk) env hlen_r hcan h
      have hlen_r1 : restX1.length ≤ n := by
        have : rest.length = p.enc.length + restX1.length := by rw [hrx1, List.length_append]
        omega
      let v1 : Nat → Bool := fun i => (env1 (bin i)).getD false
      obtain ⟨hys1, hrun1⟩ := hcont1 v1 (envCanon_compat hcan1)
      rw [evalRun] at hrun1
      obtain ⟨q, restX2, restY2, env2, hrx2, hcan2, hext2, hvars2, hcont2⟩ :=
        ih restX1 restY1 (.eitherR (p.val v1) :: stk) env1 hlen_r1 hcan1 hrun1
      have h4 : codeNat 4 = [true, true, true, false, true, false, false] := by decide
      refine ⟨BF.either p q, restX2, restY2, env2, ?_, hcan2,
              fun bs b hbs => hext2 bs b (hext1 bs b hbs), ?_, ?_⟩
      · simp only [BF.enc, h4, List.append_assoc, List.cons_append, List.nil_append, hrx1, hrx2]
      · intro i hi
        simp only [BF.vars, List.mem_append] at hi
        rcases hi with hip | hiq
        · rcases Option.isSome_iff_exists.mp (hvars1 i hip) with ⟨b, hb⟩
          rw [hext2 (bin i) b hb]; rfl
        · exact hvars2 i hiq
      · intro v hcomp2
        have hcomp1 : envCompat env1 v := fun bs b hbs => hcomp2 bs b (hext2 bs b hbs)
        have hagree : ∀ i ∈ p.vars, v i = v1 i := by
          intro i hi
          rcases Option.isSome_iff_exists.mp (hvars1 i hi) with ⟨b, hb⟩
          have hv := (hcomp1 (bin i) b hb).2.2
          rw [unsigned_bin] at hv
          simp [v1, hb, hv]
        have hpval : p.val v = p.val v1 := bf_val_congr hagree
        have hpvars : p.vars.map v = p.vars.map v1 := List.map_congr_left hagree
        obtain ⟨hys2, hrun2⟩ := hcont2 v hcomp2
        rw [evalRun] at hrun2
        refine ⟨?_, ?_⟩
        · simp only [BF.vars, List.map_append, hpvars, hys1, hys2, List.append_assoc]
        · simpa [BF.val, hpval] using hrun2
    | [] | [true] | [false] | true :: false :: [] | true :: true :: []
    | true :: false :: true :: [] | true :: true :: false :: []
    | true :: true :: false :: true :: [] | true :: true :: true :: []
    | true :: true :: true :: false :: [] | true :: true :: true :: false :: true :: []
    | true :: true :: true :: false :: true :: false :: []
    | false :: _ :: _ | true :: true :: false :: false :: _
    | true :: true :: true :: true :: _ | true :: true :: true :: false :: false :: _
    | true :: true :: true :: false :: true :: true :: _
    | true :: true :: true :: false :: true :: false :: true :: _ =>
      simp [evalRun] at h

private lemma evalCheck_iff_Check (z : Bits) : evalCheck z = true ↔ Check z := by
  constructor
  · intro h
    unfold evalCheck at h
    cases hsp : splitPair z with
    | none => simp [hsp] at h
    | some p =>
      rcases p with ⟨x, y⟩
      simp only [hsp] at h
      have hz : z = pair x y := (splitPair_iff z x y).mp hsp
      obtain ⟨f, restX, restY, env', hrx, hcan', _, _, hcont⟩ :=
        evalRun_sound x.length x y [] (fun _ => none) (le_refl _) (fun _ _ h0 => by cases h0) h
      let v : Nat → Bool := fun i => (env' (bin i)).getD false
      obtain ⟨hys, hfin⟩ := hcont v (envCanon_compat hcan')
      rw [evalRun] at hfin
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hfin
      rcases hfin with ⟨⟨rfl, rfl⟩, hval⟩
      simp only [List.append_nil] at hrx hys
      exact ⟨f, v, by rw [hz, hrx, hys], hval⟩
  · rintro ⟨f, v, rfl, hv⟩
    unfold evalCheck
    rw [(splitPair_iff _ f.enc (f.vars.map v)).mpr rfl]
    have hcomp0 : envCompat (fun _ => none) v := fun _ _ h0 => by cases h0
    have h := evalRun_enc f v [] [] [] (fun _ => none) hcomp0
    simp only [List.append_nil] at h
    obtain ⟨env', _, _, hrun⟩ := h
    dsimp only; rw [hrun, evalRun]; simp [hv]

/-! ### Part 3: Linear-time word-RAM machine simulating `evalCheck` -/

private abbrev L_UNPACK : Nat := 8
private abbrev L_SPLIT : Nat := 20
private abbrev L_SPLIT_LOOP : Nat := 21
private abbrev L_PARSE : Nat := 36
private abbrev L_TAG11 : Nat := 53
private abbrev L_TAG111 : Nat := 68
private abbrev L_VAR : Nat := 88
private abbrev L_VAR_ONES : Nat := 89
private abbrev L_TRIE_LOOP : Nat := 101
private abbrev L_VAR_LEAF : Nat := 117
private abbrev L_REDUCE : Nat := 131
private abbrev L_FINISH : Nat := 160
private abbrev L_ACCEPT : Nat := 166
private abbrev L_REJECT : Nat := 167

private def verProg : Program :=
  [ -- 0..7: startup constants & unpack init
    .lit 1 0,                       -- 0: r1 := 0
    .lit 2 1,                       -- 1: r2 := 1
    .invert 13 1,                   -- 2: r13 := ~~~0
    .binary .shr 13 13 2,           -- 3: r13 := (~~~0) >>> 1
    .invert 13 13,                  -- 4: r13 := 2^(w-1) (msbMask)
    .lit 4 0,                       -- 5: pos := 0
    .lit 10 0,                      -- 6: wordIdx := 0
    .lit 12 0,                      -- 7: mask := 0
    -- 8..19: L_UNPACK: unpack z[0..N-1] into mem[0..N-1]
    .ifEq 4 0 L_SPLIT,              -- 8: if pos == N goto L_SPLIT
    .ifEq 12 1 11,                  -- 9: if mask == 0 goto 11
    .jump 14,                       -- 10
    .input 11 10,                   -- 11: curWord := input[wordIdx]
    .binary .add 10 10 2,           -- 12: wordIdx++
    .copy 12 13,                    -- 13: mask := msbMask
    .binary .band 14 11 12,         -- 14: bitVal := curWord &&& mask
    .ifEq 14 1 17,                  -- 15: if bitVal == 0 goto 17 (mem[pos] already 0)
    .store 4 2,                     -- 16: mem[pos] := 1
    .binary .shr 12 12 2,           -- 17: mask := mask >>> 1
    .binary .add 4 4 2,             -- 18: pos++
    .jump L_UNPACK,                 -- 19
    -- 20..35: L_SPLIT: parse pair x y = 1^L 0 x y, init stack & trie
    .lit 4 0,                       -- 20: L := 0
    .ifEq 4 0 L_REJECT,             -- 21 (L_SPLIT_LOOP): if L == N reject
    .load 10 4,                     -- 22: r10 := mem[L]
    .ifEq 10 1 26,                  -- 23: if mem[L] == 0 goto 26
    .binary .add 4 4 2,             -- 24: L++
    .jump L_SPLIT_LOOP,             -- 25
    .binary .add 3 4 4,             -- 26: r3 := 2 * L
    .binary .add 3 3 2,             -- 27: endX := 2 * L + 1
    .ifLt 0 3 L_REJECT,             -- 28: if N < endX reject
    .binary .add 4 4 2,             -- 29: posX := L + 1
    .copy 5 3,                      -- 30: posY := endX
    .copy 6 0,                      -- 31: sp := N
    .lit 10 2,                      -- 32: r10 := 2
    .binary .shl 7 0 10,            -- 33: trieBase := 4 * N
    .lit 8 2,                       -- 34: nextNode := 2
    .jump L_PARSE,                  -- 35
    -- 36..52: L_PARSE (bits 0, 1, 2 for 100=var / 101=const)
    .ifEq 4 3 L_REJECT,             -- 36: read bit 0
    .load 10 4,                     -- 37
    .binary .add 4 4 2,             -- 38
    .ifEq 10 1 L_REJECT,            -- 39: must be 1
    .ifEq 4 3 L_REJECT,             -- 40: read bit 1
    .load 10 4,                     -- 41
    .binary .add 4 4 2,             -- 42
    .ifEq 10 1 45,                  -- 43: if 0 goto 45 (10...)
    .jump L_TAG11,                  -- 44: else 11...
    .ifEq 4 3 L_REJECT,             -- 45: read bit 2
    .load 10 4,                     -- 46
    .binary .add 4 4 2,             -- 47
    .ifEq 10 1 L_VAR,               -- 48: if 0 -> 100 (var)
    .ifEq 4 3 L_REJECT,             -- 49: 101 (const): read bit b into r9 (val)
    .load 9 4,                      -- 50
    .binary .add 4 4 2,             -- 51
    .jump L_REDUCE,                 -- 52
    -- 53..67: L_TAG11 (11010=neg, 11011=both, 111...=either)
    .ifEq 4 3 L_REJECT,             -- 53: read bit 2
    .load 10 4,                     -- 54
    .binary .add 4 4 2,             -- 55
    .ifEq 10 1 58,                  -- 56: if 0 -> 110...
    .jump L_TAG111,                 -- 57: else -> 111...
    .ifEq 4 3 L_REJECT,             -- 58: read bit 3 (must be 1)
    .load 10 4,                     -- 59
    .binary .add 4 4 2,             -- 60
    .ifEq 10 1 L_REJECT,            -- 61
    .ifEq 4 3 L_REJECT,             -- 62: read bit 4 (0=neg, 1=bothL)
    .load 10 4,                     -- 63
    .binary .add 4 4 2,             -- 64
    .store 6 10,                    -- 65: push op (0 or 1)
    .binary .add 6 6 2,             -- 66: sp++
    .jump L_PARSE,                  -- 67
    -- 68..87: L_TAG111 (1110100 = either)
    .ifEq 4 3 L_REJECT,             -- 68: bit 3 == 0
    .load 10 4,                     -- 69
    .binary .add 4 4 2,             -- 70
    .ifEq 10 2 L_REJECT,            -- 71
    .ifEq 4 3 L_REJECT,             -- 72: bit 4 == 1
    .load 10 4,                     -- 73
    .binary .add 4 4 2,             -- 74
    .ifEq 10 1 L_REJECT,            -- 75
    .ifEq 4 3 L_REJECT,             -- 76: bit 5 == 0
    .load 10 4,                     -- 77
    .binary .add 4 4 2,             -- 78
    .ifEq 10 2 L_REJECT,            -- 79
    .ifEq 4 3 L_REJECT,             -- 80: bit 6 == 0
    .load 10 4,                     -- 81
    .binary .add 4 4 2,             -- 82
    .ifEq 10 2 L_REJECT,            -- 83
    .lit 10 2,                      -- 84: OP_EITHER_L = 2
    .store 6 10,                    -- 85: push 2
    .binary .add 6 6 2,             -- 86: sp++
    .jump L_PARSE,                  -- 87
    -- 88..130: L_VAR: parse codeNat i, walk/insert binary trie, check witness bit
    .lit 11 0,                      -- 88: len := 0
    .ifEq 4 3 L_REJECT,             -- 89 (L_VAR_ONES): EOF before '0'
    .load 10 4,                     -- 90
    .binary .add 4 4 2,             -- 91
    .ifEq 10 1 95,                  -- 92: if bit == 0 goto 95
    .binary .add 11 11 2,           -- 93: len++
    .jump L_VAR_ONES,               -- 94
    .ifEq 11 1 L_REJECT,            -- 95: len == 0 -> reject
    .ifEq 11 2 100,                 -- 96: len == 1 -> skip leading-1 check
    .ifEq 4 3 L_REJECT,             -- 97: peek first bit of bin i
    .load 10 4,                     -- 98
    .ifEq 10 1 L_REJECT,            -- 99: leading bit must be 1
    .lit 12 1,                      -- 100: cur := 1 (trie root)
    .ifEq 11 1 L_VAR_LEAF,          -- 101 (L_TRIE_LOOP): if len == 0 goto L_VAR_LEAF
    .ifEq 4 3 L_REJECT,             -- 102: read next bit of bin i
    .load 10 4,                     -- 103
    .binary .add 4 4 2,             -- 104
    .lit 13 2,                      -- 105: shift amount 2
    .binary .shl 13 12 13,          -- 106: r13 := 4 * cur
    .binary .add 13 7 13,           -- 107: r13 := trieBase + 4 * cur
    .binary .add 13 13 10,          -- 108: addr := trieBase + 4 * cur + bit
    .load 12 13,                    -- 109: cur := mem[addr]
    .ifEq 12 1 112,                 -- 110: if child == 0 allocate
    .jump 115,                      -- 111
    .copy 12 8,                     -- 112: cur := nextNode
    .store 13 8,                    -- 113: mem[addr] := nextNode
    .binary .add 8 8 2,             -- 114: nextNode++
    .binary .sub 11 11 2,           -- 115: len--
    .jump L_TRIE_LOOP,              -- 116
    .ifEq 5 0 L_REJECT,             -- 117 (L_VAR_LEAF): if posY == N reject
    .load 9 5,                      -- 118: val := mem[posY]
    .binary .add 5 5 2,             -- 119: posY++
    .lit 13 2,                      -- 120: r13 := 2
    .binary .shl 14 12 13,          -- 121: r14 := 4 * cur
    .binary .add 14 7 14,           -- 122: r14 := trieBase + 4 * cur
    .binary .add 14 14 13,          -- 123: valAddr := trieBase + 4 * cur + 2
    .load 15 14,                    -- 124: stored := mem[valAddr]
    .binary .add 10 9 2,            -- 125: expected := val + 1
    .ifEq 15 1 129,                 -- 126: if stored == 0 goto 129
    .ifEq 15 10 L_REDUCE,           -- 127: if stored == expected goto L_REDUCE
    .jump L_REJECT,                 -- 128: conflict!
    .store 14 10,                   -- 129: mem[valAddr] := val + 1
    .jump L_REDUCE,                 -- 130
    -- 131..159: L_REDUCE
    .ifEq 6 0 L_FINISH,             -- 131: if sp == N goto L_FINISH
    .binary .sub 6 6 2,             -- 132: sp--
    .load 10 6,                     -- 133: op := mem[sp]
    .ifEq 10 1 146,                 -- 134: op == 0 (neg)
    .ifEq 10 2 148,                 -- 135: op == 1 (bothL)
    .lit 11 2,                      -- 136
    .ifEq 10 11 153,                -- 137: op == 2 (eitherL)
    .lit 11 3,                      -- 138
    .ifEq 10 11 158,                -- 139: op == 3 (bothR false)
    .lit 11 4,                      -- 140
    .ifEq 10 11 L_REDUCE,           -- 141: op == 4 (bothR true)
    .lit 11 5,                      -- 142
    .ifEq 10 11 L_REDUCE,           -- 143: op == 5 (eitherR false)
    .lit 9 1,                       -- 144: op == 6 (eitherR true): val := 1
    .jump L_REDUCE,                 -- 145
    .binary .sub 9 2 9,             -- 146: op == 0 (neg): val := 1 - val
    .jump L_REDUCE,                 -- 147
    .lit 11 3,                      -- 148: op == 1 (bothL): push 3 + val
    .binary .add 11 11 9,           -- 149
    .store 6 11,                    -- 150
    .binary .add 6 6 2,             -- 151
    .jump L_PARSE,                  -- 152
    .lit 11 5,                      -- 153: op == 2 (eitherL): push 5 + val
    .binary .add 11 11 9,           -- 154
    .store 6 11,                    -- 155
    .binary .add 6 6 2,             -- 156
    .jump L_PARSE,                  -- 157
    .lit 9 0,                       -- 158: op == 3 (bothR false): val := 0
    .jump L_REDUCE,                 -- 159
    -- 160..167: L_FINISH, L_ACCEPT, L_REJECT
    .ifEq 4 3 162,                  -- 160: posX == endX?
    .halt false,                    -- 161
    .ifEq 5 0 164,                  -- 162: posY == N?
    .halt false,                    -- 163
    .ifEq 9 2 L_ACCEPT,             -- 164: val == 1?
    .halt false,                    -- 165
    .halt true,                     -- 166 (L_ACCEPT)
    .halt false                     -- 167 (L_REJECT)
  ]

private def isLegalInstr : Instr → Bool
  | .mulHigh .. | .loadWide .. | .storeWide .. | .random .. | .bit .. => false
  | .binary .quot .. | .binary .rem .. | .binary .mul .. => false
  | _ => true

private lemma restricted_of_all {p : Program} (h : p.all isLegalInstr = true) :
    restricted false false false false false p := by
  intro i hi
  have h1 := List.all_eq_true.mp h i hi
  cases i with
  | binary op _ _ _ => cases op <;> simp [isLegalInstr] at h1 ⊢
  | _ => simp [isLegalInstr] at h1 ⊢

private def verMachine : Machine where
  prog := verProg
  factor := 5
  positive := by decide
  legal := restricted_of_all (by decide)

private lemma ver_width_bounds (z : Bits) :
    5 ≤ verMachine.width z ∧ 16 * z.length + 32 ≤ 2 ^ verMachine.width z := by
  have hclog_ge1 : 1 ≤ clog (z.length + 2) := by
    unfold clog; rw [if_neg (by omega)]; omega
  have hpow_ge : z.length + 2 ≤ 2 ^ clog (z.length + 2) := by
    unfold clog; rw [if_neg (by omega)]
    have hne : z.length + 2 - 1 ≠ 0 := by omega
    have hlt : z.length + 2 - 1 < 2 ^ ((z.length + 2 - 1).log2 + 1) :=
      (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
    omega
  have hw_eq : verMachine.width z = 5 * clog (z.length + 2) := rfl
  have hw5 : 5 ≤ verMachine.width z := by rw [hw_eq]; omega
  have hmul : 2 ^ verMachine.width z =
      2 ^ clog (z.length + 2) * 2 ^ (4 * clog (z.length + 2)) := by
    rw [← pow_add, hw_eq]; congr 1; omega
  have h16 : 16 ≤ 2 ^ (4 * clog (z.length + 2)) := by
    have : 4 ≤ 4 * clog (z.length + 2) := by omega
    have := Nat.pow_le_pow_right (by omega : 0 < 2) this
    omega
  exact ⟨hw5, by nlinarith⟩

private lemma msbMask_val {w : Nat} (hw : 2 ≤ w) :
    ~~~((~~~(BitVec.ofNat w 0)).ushiftRight (BitVec.ofNat w 1).toNat) = BitVec.ofNat w (2 ^ (w - 1)) := by
  have h1 : (BitVec.ofNat w 1).toNat = 1 := by
    simp only [BitVec.toNat_ofNat]
    have : 1 < 2 ^ w := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hw; omega
    exact Nat.mod_eq_of_lt this
  rw [h1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (~~~((~~~(BitVec.ofNat w 0)) >>> 1)).getLsbD i = (BitVec.ofNat w (2 ^ (w - 1))).getLsbD i
  rw [BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
  rw [decide_eq_true hi, Bool.true_and, Nat.testBit_two_pow]
  by_cases htop : i = w - 1
  · rw [BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
    simp [htop]; omega
  · have hlt : 1 + i < w := by omega
    rw [BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
    simp [hlt, show w - 1 ≠ i by omega]

private lemma packed_getBit {w : Nat} (hw : 1 ≤ w) (x : Bits) (pos : Nat) (hpos : pos < x.length) :
    let q := pos / w
    let k := pos % w
    let word := BitVec.ofNat w ((packed w x).getD q 0)
    (word &&& BitVec.ofNat w (2 ^ (w - 1 - k)) != BitVec.ofNat w 0) = x[pos]'hpos := by
  intro q k word
  have hk : k < w := Nat.mod_lt pos (by omega)
  have hpos_eq : q * w + k = pos := by
    have := Nat.div_add_mod pos w
    dsimp [q, k]; linarith
  have hq_lt : q < (packed w x).length := by
    unfold packed
    rw [List.length_map, List.length_range]
    have hmul : q * w + 1 ≤ x.length := by omega
    have hle : (q + 1) * w ≤ x.length + w - 1 := by
      have : (q + 1) * w = q * w + w := by ring
      omega
    have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < w)).mpr hle
    omega
  have hword_val : (packed w x).getD q 0 =
      unsigned ((List.range w).map (fun j => x.getD (q * w + j) false)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt, Option.getD_some]
    simp only [packed, List.getElem_map, List.getElem_range]
  have hbit_eq : word.getLsbD (w - 1 - k) = x[pos]'hpos := by
    dsimp [word]
    rw [hword_val, BitVec.getLsbD_ofNat]
    have hlt_w : w - 1 - k < w := by omega
    rw [decide_eq_true hlt_w, Bool.true_and]
    rw [unsigned_testBit _ (w - 1 - k) (by simp; omega)]
    simp only [List.length_map, List.length_range]
    have hidx : w - 1 - (w - 1 - k) = k := by omega
    rw [List.getElem_map, List.getElem_range]
    simp only [hidx]
    rw [hpos_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
  have hand_eq : (word &&& BitVec.ofNat w (2 ^ (w - 1 - k)) != BitVec.ofNat w 0) =
      word.getLsbD (w - 1 - k) := by
    cases hb : word.getLsbD (w - 1 - k) with
    | false =>
      have hz : word &&& BitVec.ofNat w (2 ^ (w - 1 - k)) = BitVec.ofNat w 0 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_and]
        by_cases heq : i = w - 1 - k
        · rw [heq, hb]; simp
        · rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
          simp [show w - 1 - k ≠ i by omega]
      rw [hz]; simp
    | true =>
      have hne : word &&& BitVec.ofNat w (2 ^ (w - 1 - k)) ≠ BitVec.ofNat w 0 := by
        intro hz
        have hget := congr_arg (fun v : BitVec w => v.getLsbD (w - 1 - k)) hz
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hb, Bool.true_and,
                   Nat.testBit_two_pow_self] at hget
        have hlt_w : w - 1 - k < w := by omega
        simp [hlt_w] at hget
      rw [bne_iff_ne]; exact hne
  rw [hand_eq, hbit_eq]

private lemma shr_one_pow2 {w j : Nat} (hw : 2 ≤ w) (hj : j < w) :
    (BitVec.ofNat w (2 ^ j)).ushiftRight (BitVec.ofNat w 1).toNat =
      if j = 0 then BitVec.ofNat w 0 else BitVec.ofNat w (2 ^ (j - 1)) := by
  have h1 : (BitVec.ofNat w 1).toNat = 1 := by
    simp only [BitVec.toNat_ofNat]
    have : 1 < 2 ^ w := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hw; omega
    exact Nat.mod_eq_of_lt this
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat w (2 ^ j)) >>> 1).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have hpow_lt : 2 ^ j < 2 ^ w := Nat.pow_lt_pow_right (by omega) hj
  rw [Nat.mod_eq_of_lt hpow_lt]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · rw [if_neg hj0, BitVec.toNat_ofNat]
    have hpow_lt2 : 2 ^ (j - 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [Nat.mod_eq_of_lt hpow_lt2]
    have hmul : 2 ^ j = 2 ^ (j - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [hmul, Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mul_div_cancel _ (by omega)]

private lemma bv_eq_iff_nat {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (BitVec.ofNat w a == BitVec.ofNat w b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat w a ≠ BitVec.ofNat w b := by
      intro heq
      have ht := congr_arg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
      exact h ht
    simp [hne, h]

private lemma bv_ult_iff_nat {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (BitVec.ofNat w a).ult (BitVec.ofNat w b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private lemma bv_add_ofNat {w a b : Nat} :
    BitVec.ofNat w a + BitVec.ofNat w b = BitVec.ofNat w (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

private lemma bv_sub_ofNat {w a b : Nat} (h : b ≤ a) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a - b) := by
  have hadd : BitVec.ofNat w (a - b) + BitVec.ofNat w b = BitVec.ofNat w a := by
    rw [bv_add_ofNat, Nat.sub_add_cancel h]
  exact (eq_sub_of_add_eq hadd).symm

private lemma bv_shl_two {w a : Nat} (hw : 3 ≤ w) :
    (BitVec.ofNat w a).shiftLeft (BitVec.ofNat w 2).toNat = BitVec.ofNat w (4 * a) := by
  have h2 : (BitVec.ofNat w 2).toNat = 2 := by
    simp only [BitVec.toNat_ofNat]
    have : 2 < 2 ^ w := by have := Nat.pow_le_pow_right (by omega : 0 < 2) hw; omega
    exact Nat.mod_eq_of_lt this
  rw [h2]
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat w a) <<< 2).toNat = (BitVec.ofNat w (4 * a)).toNat
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq]
  have h4 : 2 ^ 2 = 4 := by decide
  rw [h4, Nat.mul_comm 4 a, Nat.mod_mul_mod]

private lemma run_step_go {w t : Nat} {r : Fin (t + 1) → BitVec w} {s u : State w}
    (hstep : step verProg s = .go u) :
    run verProg (t + 1) r s = run verProg t (fun i => r i.succ) u := by
  simp only [run, hstep]

private lemma run_step_halt {w t : Nat} {r : Fin (t + 1) → BitVec w} {s : State w} {b : Bool}
    (hstep : step verProg s = .halt b) :
    run verProg (t + 1) r s = some (b, s.outRev.reverse.map BitVec.toNat) := by
  simp only [run, hstep]

private lemma step_ifEq {w : Nat} {s : State w} {k i j l : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.ifEq i j l)) :
    step verProg s = .go { s with pc := if (s.reg i == s.reg j) = true then l else k + 1 } := by
  unfold step; rw [hpc, hi]

private lemma step_ifLt {w : Nat} {s : State w} {k i j l : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.ifLt i j l)) :
    step verProg s = .go { s with pc := if (s.reg i).ult (s.reg j) = true then l else k + 1 } := by
  unfold step; rw [hpc, hi]

private lemma step_jump {w : Nat} {s : State w} {k l : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.jump l)) :
    step verProg s = .go { s with pc := l } := by
  unfold step; rw [hpc, hi]; rfl

private lemma step_lit {w : Nat} {s : State w} {k d v : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.lit d v)) :
    step verProg s = .go { s with pc := k + 1, reg := fun r => if r = d then BitVec.ofNat w v else s.reg r } := by
  unfold step; rw [hpc, hi]

private lemma step_copy {w : Nat} {s : State w} {k d i : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.copy d i)) :
    step verProg s = .go { s with pc := k + 1, reg := fun r => if r = d then s.reg i else s.reg r } := by
  unfold step; rw [hpc, hi]

private lemma step_invert {w : Nat} {s : State w} {k d i : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.invert d i)) :
    step verProg s = .go { s with pc := k + 1, reg := fun r => if r = d then ~~~(s.reg i) else s.reg r } := by
  unfold step; rw [hpc, hi]

private lemma step_input {w : Nat} {s : State w} {k d i : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.input d i)) :
    step verProg s = .go { s with pc := k + 1, reg := fun r => if r = d then s.input (s.reg i) else s.reg r } := by
  unfold step; rw [hpc, hi]

private lemma step_load {w : Nat} {s : State w} {k d i : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.load d i)) (hlim : s.limit = 0) :
    step verProg s = .go { s with pc := k + 1, reg := fun r => if r = d then s.mem (s.reg i).toNat else s.reg r } := by
  unfold step; rw [hpc, hi]; simp [hlim]

private lemma step_store {w : Nat} {s : State w} {k i j : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.store i j)) (hlim : s.limit = 0) :
    step verProg s = .go { s with pc := k + 1, mem := fun a => if a = (s.reg i).toNat then s.reg j else s.mem a } := by
  unfold step; rw [hpc, hi]; simp [hlim]

private lemma step_add {w : Nat} {s : State w} {k d i j : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.binary .add d i j)) :
    step verProg s = .go { s with pc := k + 1, reg := fun r => if r = d then s.reg i + s.reg j else s.reg r } := by
  unfold step; rw [hpc, hi]; rfl

private lemma step_sub {w : Nat} {s : State w} {k d i j : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.binary .sub d i j)) :
    step verProg s = .go { s with pc := k + 1, reg := fun r => if r = d then s.reg i - s.reg j else s.reg r } := by
  unfold step; rw [hpc, hi]; rfl

private lemma step_band {w : Nat} {s : State w} {k d i j : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.binary .band d i j)) :
    step verProg s = .go { s with pc := k + 1, reg := fun r => if r = d then s.reg i &&& s.reg j else s.reg r } := by
  unfold step; rw [hpc, hi]; rfl

private lemma step_shl {w : Nat} {s : State w} {k d i j : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.binary .shl d i j)) :
    step verProg s = .go { s with pc := k + 1, reg := fun r => if r = d then (if (s.reg j).toNat ≥ w then 0 else (s.reg i).shiftLeft (s.reg j).toNat) else s.reg r } := by
  unfold step; rw [hpc, hi]; rfl

private lemma step_shr {w : Nat} {s : State w} {k d i j : Nat}
    (hpc : s.pc = k) (hi : verProg[k]? = some (.binary .shr d i j)) :
    step verProg s = .go { s with pc := k + 1, reg := fun r => if r = d then (if (s.reg j).toNat ≥ w then 0 else (s.reg i).ushiftRight (s.reg j).toNat) else s.reg r } := by
  unfold step; rw [hpc, hi]; rfl

private lemma run_reject {w : Nat} {s : State w} {t : Nat} (ht : 1 ≤ t) (hpc : s.pc = L_REJECT) :
    ∃ out, run verProg t (fun _ => 0) s = some (false, out) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have h1 : step verProg s = .halt false := by unfold step; rw [hpc]; rfl
  rw [run_step_halt h1]
  exact ⟨_, rfl⟩

private structure UnpackInv (z : Bits) (s : State (verMachine.width z)) (pos : Nat) : Prop where
  pc_eq : s.pc = L_UNPACK
  lim_eq : s.limit = 0
  input_eq : s.input = fun i => BitVec.ofNat (verMachine.width z) ((packed (verMachine.width z) z).getD i.toNat 0)
  r0_eq : s.reg 0 = BitVec.ofNat (verMachine.width z) z.length
  r1_eq : s.reg 1 = BitVec.ofNat (verMachine.width z) 0
  r2_eq : s.reg 2 = BitVec.ofNat (verMachine.width z) 1
  r4_eq : s.reg 4 = BitVec.ofNat (verMachine.width z) pos
  r13_eq : s.reg 13 = BitVec.ofNat (verMachine.width z) (2 ^ (verMachine.width z - 1))
  pos_le : pos ≤ z.length
  mem_lo : ∀ i (hi : i < pos), s.mem i = BitVec.ofNat (verMachine.width z) (z[i]'(by omega)).toNat
  mem_hi : ∀ a, pos ≤ a → s.mem a = BitVec.ofNat (verMachine.width z) 0
  stream :
    (s.reg 12 = BitVec.ofNat (verMachine.width z) 0 ∧
      pos % verMachine.width z = 0 ∧
      s.reg 10 = BitVec.ofNat (verMachine.width z) (pos / verMachine.width z)) ∨
    (pos % verMachine.width z ≠ 0 ∧
      s.reg 10 = BitVec.ofNat (verMachine.width z) (pos / verMachine.width z + 1) ∧
      s.reg 11 = BitVec.ofNat (verMachine.width z) ((packed (verMachine.width z) z).getD (pos / verMachine.width z) 0) ∧
      s.reg 12 = BitVec.ofNat (verMachine.width z) (2 ^ (verMachine.width z - 1 - pos % verMachine.width z)))

private lemma unpack_loop_sim (z : Bits) :
    ∀ (remLen pos : Nat) (s : State (verMachine.width z)) (t : Nat),
      z.length - pos = remLen →
      UnpackInv z s pos →
      12 * remLen + 1 ≤ t →
      ∃ (sOut : State (verMachine.width z)) (d : Nat),
        d ≤ 12 * remLen + 1 ∧
        run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) sOut ∧
        sOut.pc = L_SPLIT ∧ sOut.limit = 0 ∧
        sOut.reg 0 = BitVec.ofNat (verMachine.width z) z.length ∧
        sOut.reg 1 = BitVec.ofNat (verMachine.width z) 0 ∧
        sOut.reg 2 = BitVec.ofNat (verMachine.width z) 1 ∧
        (∀ i (hi : i < z.length), sOut.mem i = BitVec.ofNat (verMachine.width z) (z[i]'hi).toNat) ∧
        (∀ a, z.length ≤ a → sOut.mem a = BitVec.ofNat (verMachine.width z) 0) := by
  intro remLen
  induction remLen with
  | zero =>
    intro pos s t hrem hinv ht
    have hpe : pos = z.length := by have := hinv.pos_le; omega
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h1 : step verProg s = .go { s with pc := L_SPLIT } := by
      rw [step_ifEq hinv.pc_eq rfl, hinv.r4_eq, hinv.r0_eq, hpe]; simp
    refine ⟨{ s with pc := L_SPLIT }, 1, by omega, ?_, rfl, hinv.lim_eq, hinv.r0_eq, hinv.r1_eq, hinv.r2_eq,
            fun i hi => hinv.mem_lo i (by omega), fun a ha => hinv.mem_hi a (by omega)⟩
    rw [Nat.add_sub_cancel, run_step_go h1]
  | succ remLen ih =>
    intro pos s t hrem hinv ht
    have hpos_lt : pos < z.length := by omega
    have ⟨hw5, hlen_lt⟩ := ver_width_bounds z
    have hne : (s.reg 4 == s.reg 0) = false := by
      rw [hinv.r4_eq, hinv.r0_eq, bv_eq_iff_nat (by omega) (by omega)]
      simp [Nat.ne_of_lt hpos_lt]
    obtain ⟨t1, rfl⟩ : ∃ t1, t = t1 + 1 := ⟨t - 1, by omega⟩
    have hs8 : step verProg s = .go { s with pc := 9 } := by
      rw [step_ifEq hinv.pc_eq rfl, hne]; rfl
    let wordVal := BitVec.ofNat (verMachine.width z) ((packed (verMachine.width z) z).getD (pos / verMachine.width z) 0)
    let maskVal := BitVec.ofNat (verMachine.width z) (2 ^ (verMachine.width z - 1 - pos % verMachine.width z))
    let qNext := pos / verMachine.width z + 1
    have hq_lt : pos / verMachine.width z < 2 ^ verMachine.width z := by
      have : pos / verMachine.width z ≤ pos := Nat.div_le_self _ _
      omega
    have hprep : ∃ (s14 : State (verMachine.width z)) (dp : Nat), dp ≤ 4 ∧
        run verProg t1 (fun _ => 0) { s with pc := 9 } = run verProg (t1 - dp) (fun _ => 0) s14 ∧
        s14.pc = 14 ∧ s14.limit = 0 ∧ s14.input = s.input ∧ s14.mem = s.mem ∧
        s14.reg 0 = s.reg 0 ∧ s14.reg 1 = s.reg 1 ∧ s14.reg 2 = s.reg 2 ∧ s14.reg 4 = s.reg 4 ∧
        s14.reg 10 = BitVec.ofNat (verMachine.width z) qNext ∧ s14.reg 11 = wordVal ∧
        s14.reg 12 = maskVal ∧ s14.reg 13 = s.reg 13 := by
      rcases hinv.stream with ⟨hm0, hmod0, hr10⟩ | ⟨hmod_ne, hr10, hr11, hr12⟩
      · obtain ⟨t', ht'⟩ : ∃ t', t1 = t' + 4 := ⟨t1 - 4, by omega⟩
        have hs9 : step verProg { s with pc := 9 } = .go { s with pc := 11 } := by
          rw [step_ifEq rfl rfl]; simp [hm0, hinv.r1_eq]
        let s12 : State (verMachine.width z) := { s with pc := 12, reg := fun j => if j = 11 then wordVal else s.reg j }
        have hs11 : step verProg { s with pc := 11 } = .go s12 := by
          rw [step_input rfl rfl]; simp only [s12, hinv.input_eq, hr10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt, wordVal]
        let s13 : State (verMachine.width z) := { s12 with pc := 13, reg := fun j => if j = 10 then BitVec.ofNat (verMachine.width z) qNext else s12.reg j }
        have hs12 : step verProg s12 = .go s13 := by
          rw [step_add rfl rfl]; simp [s13, s12, hr10, hinv.r2_eq, bv_add_ofNat, qNext]
        let s14 : State (verMachine.width z) := { s13 with pc := 14, reg := fun j => if j = 12 then maskVal else s13.reg j }
        have hs13 : step verProg s13 = .go s14 := by
          rw [step_copy rfl rfl]; simp [s14, s13, s12, hinv.r13_eq, maskVal, hmod0]
        refine ⟨s14, 4, by omega, ?_, rfl, hinv.lim_eq, rfl, rfl,
                by simp [s14, s13, s12], by simp [s14, s13, s12], by simp [s14, s13, s12], by simp [s14, s13, s12],
                by simp [s14, s13], by simp [s14, s13, s12], by simp [s14], by simp [s14, s13, s12]⟩
        rw [ht', Nat.add_sub_cancel, run_step_go hs9, run_step_go hs11, run_step_go hs12, run_step_go hs13]
      · obtain ⟨t', ht'⟩ : ∃ t', t1 = t' + 2 := ⟨t1 - 2, by omega⟩
        have hm_ne0 : s.reg 12 ≠ BitVec.ofNat (verMachine.width z) 0 := by
          rw [hr12]; intro hz
          have hget := congr_arg (fun v : BitVec (verMachine.width z) => v.getLsbD (verMachine.width z - 1 - pos % verMachine.width z)) hz
          have hk := Nat.mod_lt pos (by omega : 0 < verMachine.width z)
          have hlt : verMachine.width z - 1 - pos % verMachine.width z < verMachine.width z := by omega
          have hz0 : (BitVec.ofNat (verMachine.width z) 0).getLsbD (verMachine.width z - 1 - pos % verMachine.width z) = false := by simp
          rw [hz0] at hget
          simp only [BitVec.getLsbD_ofNat, hlt, decide_true, Bool.true_and, Nat.testBit_two_pow_self] at hget
          cases hget
        have hbeq : (s.reg 12 == s.reg 1) = false := by rw [hinv.r1_eq]; simp [hm_ne0]
        have hs9 : step verProg { s with pc := 9 } = .go { s with pc := 10 } := by
          rw [step_ifEq rfl rfl]; simp [hbeq]
        have hs10 : step verProg { s with pc := 10 } = .go { s with pc := 14 } := step_jump rfl rfl
        refine ⟨{ s with pc := 14 }, 2, by omega, ?_, rfl, hinv.lim_eq, rfl, rfl,
                rfl, rfl, rfl, rfl, hr10, hr11, hr12, rfl⟩
        rw [ht', Nat.add_sub_cancel, run_step_go hs9, run_step_go hs10]
    obtain ⟨s14, dp, hdp, hrun14, hpc14, hlim14, hinp14, hmem14, hr0_14, hr1_14, hr2_14, hr4_14,
            hr10_14, hr11_14, hr12_14, hr13_14⟩ := hprep
    let bitVal := wordVal &&& maskVal
    have hbit_nz : (bitVal != BitVec.ofNat (verMachine.width z) 0) = z[pos]'hpos_lt :=
      packed_getBit (by omega) z pos hpos_lt
    have hbit_eq0 : (bitVal == BitVec.ofNat (verMachine.width z) 0) = !(z[pos]'hpos_lt) := by
      cases hb : z[pos]'hpos_lt
      · rw [hb] at hbit_nz; simpa using hbit_nz
      · rw [hb] at hbit_nz; simpa using hbit_nz
    let s15 : State (verMachine.width z) := { s14 with pc := 15, reg := fun j => if j = 14 then bitVal else s14.reg j }
    have hs14 : step verProg s14 = .go s15 := by
      rw [step_band hpc14 rfl]; simp only [s15, hr11_14, hr12_14, bitVal]
    let memNext : Nat → BitVec (verMachine.width z) :=
      fun a => if a = pos then BitVec.ofNat (verMachine.width z) (z[pos]'hpos_lt).toNat else s14.mem a
    have hmem_step : ∃ (s17 : State (verMachine.width z)) (dm : Nat), dm ≤ 2 ∧
        run verProg (t1 - dp - 1) (fun _ => 0) s15 = run verProg (t1 - dp - 1 - dm) (fun _ => 0) s17 ∧
        s17.pc = 17 ∧ s17.limit = 0 ∧ s17.input = s15.input ∧ s17.reg = s15.reg ∧ s17.mem = memNext := by
      cases hb : z[pos]'hpos_lt
      · rw [hb] at hbit_eq0; simp only [Bool.not_false] at hbit_eq0
        obtain ⟨t', ht'⟩ : ∃ t', t1 - dp - 1 = t' + 1 := ⟨t1 - dp - 2, by omega⟩
        have hs15 : step verProg s15 = .go { s15 with pc := 17 } := by
          rw [step_ifEq rfl rfl]; simp [s15, hr1_14, hinv.r1_eq, hbit_eq0]
        have hmeq : s15.mem = memNext := by
          funext a
          by_cases ha : a = pos
          · simp only [memNext, ha, ↓reduceIte, hb, Bool.toNat_false]; change s14.mem pos = _; rw [hmem14, hinv.mem_hi pos (le_refl _)]
          · simp [memNext, ha, s15]
        refine ⟨{ s15 with pc := 17 }, 1, by omega, ?_, rfl, hlim14, rfl, rfl, hmeq⟩
        rw [ht', Nat.add_sub_cancel, run_step_go hs15]
      · rw [hb] at hbit_eq0; simp only [Bool.not_true] at hbit_eq0
        obtain ⟨t', ht'⟩ : ∃ t', t1 - dp - 1 = t' + 2 := ⟨t1 - dp - 3, by omega⟩
        have hs15 : step verProg s15 = .go { s15 with pc := 16 } := by
          rw [step_ifEq rfl rfl]; simp [s15, hr1_14, hinv.r1_eq, hbit_eq0]
        have hpos_toNat : (s15.reg 4).toNat = pos := by
          simp [s15, hr4_14, hinv.r4_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ verMachine.width z)]
        have hs16 : step verProg { s15 with pc := 16 } = .go { s15 with pc := 17, mem := memNext } := by
          rw [step_store (s := { s15 with pc := 16 }) rfl rfl hlim14]
          have h4 : ({ s15 with pc := 16 }.reg 4).toNat = pos := hpos_toNat
          rw [h4]; simp [s15, hr2_14, hinv.r2_eq, memNext, hb]
        refine ⟨{ s15 with pc := 17, mem := memNext }, 2, by omega, ?_, rfl, hlim14, rfl, rfl, rfl⟩
        rw [ht', Nat.add_sub_cancel, run_step_go hs15, run_step_go hs16]
    obtain ⟨s17, dm, hdm, hrun17, hpc17, hlim17, hinp17, hreg17, hmem17⟩ := hmem_step
    let maskNext := maskVal.ushiftRight (BitVec.ofNat (verMachine.width z) 1).toNat
    have hmask_next : maskNext =
        if verMachine.width z - 1 - pos % verMachine.width z = 0 then BitVec.ofNat (verMachine.width z) 0
        else BitVec.ofNat (verMachine.width z) (2 ^ (verMachine.width z - 1 - pos % verMachine.width z - 1)) :=
      shr_one_pow2 (by omega) (by have := Nat.mod_lt pos (by omega : 0 < verMachine.width z); omega)
    have hstream_next :
        (maskNext = BitVec.ofNat (verMachine.width z) 0 ∧
          (pos + 1) % verMachine.width z = 0 ∧
          BitVec.ofNat (verMachine.width z) qNext = BitVec.ofNat (verMachine.width z) ((pos + 1) / verMachine.width z)) ∨
        ((pos + 1) % verMachine.width z ≠ 0 ∧
          BitVec.ofNat (verMachine.width z) qNext = BitVec.ofNat (verMachine.width z) ((pos + 1) / verMachine.width z + 1) ∧
          wordVal = BitVec.ofNat (verMachine.width z) ((packed (verMachine.width z) z).getD ((pos + 1) / verMachine.width z) 0) ∧
          maskNext = BitVec.ofNat (verMachine.width z) (2 ^ (verMachine.width z - 1 - (pos + 1) % verMachine.width z))) := by
      have hk := Nat.mod_lt pos (by omega : 0 < verMachine.width z)
      have hdiv_mod := Nat.div_add_mod pos (verMachine.width z)
      by_cases hlast : pos % verMachine.width z + 1 = verMachine.width z
      · left
        have h0 : verMachine.width z - 1 - pos % verMachine.width z = 0 := by omega
        have hmod : (pos + 1) % verMachine.width z = 0 := by
          have : pos + 1 = (pos / verMachine.width z + 1) * verMachine.width z := by nlinarith
          rw [this, Nat.mul_mod_left]
        have hdiv : (pos + 1) / verMachine.width z = qNext := by
          have : pos + 1 = qNext * verMachine.width z := by dsimp [qNext]; nlinarith
          rw [this, Nat.mul_div_cancel _ (by omega)]
        rw [hmask_next, if_pos h0, hdiv]
        exact ⟨rfl, hmod, rfl⟩
      · right
        have hne0 : verMachine.width z - 1 - pos % verMachine.width z ≠ 0 := by omega
        have hmod : (pos + 1) % verMachine.width z = pos % verMachine.width z + 1 := by
          have h1 : pos + 1 = verMachine.width z * (pos / verMachine.width z) + (pos % verMachine.width z + 1) := by omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hdiv : (pos + 1) / verMachine.width z = pos / verMachine.width z := by
          have h1 : pos + 1 = (pos % verMachine.width z + 1) + verMachine.width z * (pos / verMachine.width z) := by omega
          rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        have hexp : verMachine.width z - 1 - pos % verMachine.width z - 1 = verMachine.width z - 1 - (pos + 1) % verMachine.width z := by omega
        rw [hmask_next, if_neg hne0, hdiv, hexp]
        exact ⟨by omega, rfl, rfl, rfl⟩
    let s18 : State (verMachine.width z) := { s17 with pc := 18, reg := fun j => if j = 12 then maskNext else s17.reg j }
    have hs17 : step verProg s17 = .go s18 := by
      have hnge : ¬ verMachine.width z ≤ 1 % 2 ^ verMachine.width z := by
        have : 1 % 2 ^ verMachine.width z ≤ 1 := Nat.mod_le _ _
        omega
      rw [step_shr hpc17 rfl]; simp [s18, hreg17, s15, hr12_14, hr2_14, hinv.r2_eq, maskNext, hnge]
    let s19 : State (verMachine.width z) := { s18 with pc := 19, reg := fun j => if j = 4 then BitVec.ofNat (verMachine.width z) (pos + 1) else s18.reg j }
    have hs18 : step verProg s18 = .go s19 := by
      rw [step_add rfl rfl]; simp [s19, s18, hreg17, s15, hr4_14, hinv.r4_eq, hr2_14, hinv.r2_eq, bv_add_ofNat]
    let s20 : State (verMachine.width z) := { s19 with pc := L_UNPACK }
    have hs19 : step verProg s19 = .go s20 := step_jump rfl rfl
    have hinvNext : UnpackInv z s20 (pos + 1) := by
      refine ⟨rfl, hlim17, by rw [show s20.input = s17.input from rfl, hinp17, show s15.input = s14.input from rfl, hinp14, hinv.input_eq],
              by simp [s20, s19, s18, hreg17, s15, hr0_14, hinv.r0_eq],
              by simp [s20, s19, s18, hreg17, s15, hr1_14, hinv.r1_eq],
              by simp [s20, s19, s18, hreg17, s15, hr2_14, hinv.r2_eq],
              by simp [s20, s19],
              by simp [s20, s19, s18, hreg17, s15, hr13_14, hinv.r13_eq],
              by omega, ?_, ?_, ?_⟩
      · intro i hi
        change s17.mem i = _
        rw [hmem17]; dsimp only [memNext]
        by_cases hip : i = pos
        · subst hip; simp
        · simp [hip, hmem14, hinv.mem_lo i (by omega)]
      · intro a ha
        change s17.mem a = _
        rw [hmem17]; dsimp only [memNext]
        simp [show a ≠ pos by omega, hmem14, hinv.mem_hi a (by omega)]
      · simp only [s20, s19, s18, hreg17, s15, hr10_14, hr11_14, show (10 : Nat) ≠ 4 by decide,
                   show (10 : Nat) ≠ 12 by decide, show (10 : Nat) ≠ 14 by decide,
                   show (11 : Nat) ≠ 4 by decide, show (11 : Nat) ≠ 12 by decide, show (11 : Nat) ≠ 14 by decide,
                   show (12 : Nat) ≠ 4 by decide, ↓reduceIte]
        exact hstream_next
    obtain ⟨t2, ht2⟩ : ∃ t2, t1 - dp - 1 - dm = t2 + 3 := ⟨t1 - dp - 1 - dm - 3, by omega⟩
    obtain ⟨sOut, dRest, hdRest, hrunRest, hrestProps⟩ := ih (pos + 1) s20 t2 (by omega) hinvNext (by omega)
    refine ⟨sOut, 1 + dp + 1 + dm + 3 + dRest, by omega, ?_, hrestProps⟩
    have hteq : t1 + 1 - (1 + dp + 1 + dm + 3 + dRest) = t2 - dRest := by omega
    rw [hteq, run_step_go hs8, hrun14]
    have ht1dp : t1 - dp = (t1 - dp - 1) + 1 := by omega
    rw [ht1dp, run_step_go hs14, hrun17, ht2, run_step_go hs17, run_step_go hs18, run_step_go hs19, hrunRest]

private lemma unpack_sim (z : Bits) (t : Nat) (ht : 12 * z.length + 10 ≤ t) :
    ∃ (sOut : State (verMachine.width z)) (d : Nat),
      d ≤ 12 * z.length + 10 ∧
      verMachine.exec z t = run verProg (t - d) (fun _ => 0) sOut ∧
      sOut.pc = L_SPLIT ∧ sOut.limit = 0 ∧
      sOut.reg 0 = BitVec.ofNat (verMachine.width z) z.length ∧
      sOut.reg 1 = BitVec.ofNat (verMachine.width z) 0 ∧
      sOut.reg 2 = BitVec.ofNat (verMachine.width z) 1 ∧
      (∀ i (hi : i < z.length), sOut.mem i = BitVec.ofNat (verMachine.width z) (z[i]'hi).toNat) ∧
      (∀ a, z.length ≤ a → sOut.mem a = BitVec.ofNat (verMachine.width z) 0) := by
  have ⟨hw5, _⟩ := ver_width_bounds z
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 8 := ⟨t - 8, by omega⟩
  unfold Machine.exec Machine.start
  let s0 : State (verMachine.width z) := init (verMachine.width z) (packed (verMachine.width z) z) [z.length]
  let s1 : State (verMachine.width z) := { s0 with pc := 1, reg := fun j => if j = 1 then BitVec.ofNat (verMachine.width z) 0 else s0.reg j }
  let s2 : State (verMachine.width z) := { s1 with pc := 2, reg := fun j => if j = 2 then BitVec.ofNat (verMachine.width z) 1 else s1.reg j }
  let s3 : State (verMachine.width z) := { s2 with pc := 3, reg := fun j => if j = 13 then ~~~(BitVec.ofNat (verMachine.width z) 0) else s2.reg j }
  let s4 : State (verMachine.width z) := { s3 with pc := 4, reg := fun j => if j = 13 then (~~~(BitVec.ofNat (verMachine.width z) 0)).ushiftRight (BitVec.ofNat (verMachine.width z) 1).toNat else s3.reg j }
  let s5 : State (verMachine.width z) := { s4 with pc := 5, reg := fun j => if j = 13 then BitVec.ofNat (verMachine.width z) (2 ^ (verMachine.width z - 1)) else s4.reg j }
  let s6 : State (verMachine.width z) := { s5 with pc := 6, reg := fun j => if j = 4 then BitVec.ofNat (verMachine.width z) 0 else s5.reg j }
  let s7 : State (verMachine.width z) := { s6 with pc := 7, reg := fun j => if j = 10 then BitVec.ofNat (verMachine.width z) 0 else s6.reg j }
  let s8 : State (verMachine.width z) := { s7 with pc := L_UNPACK, reg := fun j => if j = 12 then BitVec.ofNat (verMachine.width z) 0 else s7.reg j }
  have hs0 : step verProg s0 = .go s1 := rfl
  have hs1 : step verProg s1 = .go s2 := rfl
  have hs2 : step verProg s2 = .go s3 := by rw [step_invert rfl rfl]; simp [s3, s2, s1]
  have hs3 : step verProg s3 = .go s4 := by
    have hnge : ¬ verMachine.width z ≤ 1 % 2 ^ verMachine.width z := by
      have : 1 % 2 ^ verMachine.width z ≤ 1 := Nat.mod_le _ _
      omega
    rw [step_shr rfl rfl]; simp [s4, s3, s2, hnge]
  have hs4 : step verProg s4 = .go s5 := by
    rw [step_invert rfl rfl]
    simp only [s5, s4, ↓reduceIte, msbMask_val (by omega : 2 ≤ verMachine.width z)]
  have hs5 : step verProg s5 = .go s6 := rfl
  have hs6 : step verProg s6 = .go s7 := rfl
  have hs7 : step verProg s7 = .go s8 := rfl
  have hinv8 : UnpackInv z s8 0 := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, by omega, fun i hi => by omega,
            fun _ _ => rfl, Or.inl ⟨by simp [s8], by simp, by simp [s8, s7]⟩⟩
    · simp [s8, s7, s6, s5, s4, s3, s2, s1, s0, init]
    · simp [s8, s7, s6, s5, s4, s3, s2, s1]
    · simp [s8, s7, s6, s5, s4, s3, s2]
    · simp [s8, s7, s6]
    · simp [s8, s7, s6, s5]
  obtain ⟨sOut, dLoop, hdLoop, hrunLoop, hprops⟩ := unpack_loop_sim z z.length 0 s8 t' (by omega) hinv8 (by omega)
  refine ⟨sOut, 8 + dLoop, by omega, ?_, hprops⟩
  have hteq : t' + 8 - (8 + dLoop) = t' - dLoop := by omega
  rw [hteq]
  change run verProg (t' + 8) (fun _ => 0) s0 = _
  rw [run_step_go hs0, run_step_go hs1, run_step_go hs2, run_step_go hs3,
      run_step_go hs4, run_step_go hs5, run_step_go hs6, run_step_go hs7, hrunLoop]

private structure TrieInv (z : Bits) (mem : Nat → BitVec (verMachine.width z))
    (nextNode : Nat) (nodeOf : Bits → Option Nat) (env : Bits → Option Bool) : Prop where
  next_ge : 2 ≤ nextNode
  root_eq : nodeOf [] = some 1
  node_bounds : ∀ bs u, nodeOf bs = some u → 1 ≤ u ∧ u < nextNode
  node_inj : ∀ bs1 bs2 u, nodeOf bs1 = some u → nodeOf bs2 = some u → bs1 = bs2
  prefix_closed : ∀ bs b, (nodeOf (bs ++ [b])).isSome → (nodeOf bs).isSome
  env_dom : ∀ bs, (env bs).isSome → (nodeOf bs).isSome
  child_mem : ∀ bs u b, nodeOf bs = some u →
    mem (4 * z.length + 4 * u + b.toNat) = BitVec.ofNat (verMachine.width z) ((nodeOf (bs ++ [b])).getD 0)
  val_mem : ∀ bs u, nodeOf bs = some u →
    mem (4 * z.length + 4 * u + 2) =
      BitVec.ofNat (verMachine.width z) (match env bs with | none => 0 | some false => 1 | some true => 2)
  fresh_zero : ∀ u, nextNode ≤ u → ∀ k, k < 4 →
    mem (4 * z.length + 4 * u + k) = BitVec.ofNat (verMachine.width z) 0

private structure EvalInv (z : Bits) (L : Nat) (s : State (verMachine.width z))
    (posX posY : Nat) (stk : List Op) (nextNode : Nat)
    (nodeOf : Bits → Option Nat) (env : Bits → Option Bool) : Prop where
  lim_eq : s.limit = 0
  endX_le : 2 * L + 1 ≤ z.length
  posX_ge : L + 1 ≤ posX
  posX_le : posX ≤ 2 * L + 1
  posY_ge : 2 * L + 1 ≤ posY
  posY_le : posY ≤ z.length
  stk_le : stk.length ≤ posX - (L + 1)
  next_le : nextNode ≤ 2 + (posX - (L + 1))
  r0_eq : s.reg 0 = BitVec.ofNat (verMachine.width z) z.length
  r1_eq : s.reg 1 = BitVec.ofNat (verMachine.width z) 0
  r2_eq : s.reg 2 = BitVec.ofNat (verMachine.width z) 1
  r3_eq : s.reg 3 = BitVec.ofNat (verMachine.width z) (2 * L + 1)
  r4_eq : s.reg 4 = BitVec.ofNat (verMachine.width z) posX
  r5_eq : s.reg 5 = BitVec.ofNat (verMachine.width z) posY
  r6_eq : s.reg 6 = BitVec.ofNat (verMachine.width z) (z.length + stk.length)
  r7_eq : s.reg 7 = BitVec.ofNat (verMachine.width z) (4 * z.length)
  r8_eq : s.reg 8 = BitVec.ofNat (verMachine.width z) nextNode
  mem_bits : ∀ i (hi : i < z.length), s.mem i = BitVec.ofNat (verMachine.width z) (z[i]'hi).toNat
  mem_stk : ∀ j (hj : j < stk.length),
    s.mem (z.length + j) = BitVec.ofNat (verMachine.width z) (stk[stk.length - 1 - j]'(by omega)).code
  trie : TrieInv z s.mem nextNode nodeOf env

private lemma slice_eq_cons {z : Bits} {a b : Nat} (hab : a < b) (hb : b ≤ z.length) :
    (z.drop a).take (b - a) = z[a]'(by omega) :: (z.drop (a + 1)).take (b - (a + 1)) := by
  have h1 : z.drop a = z[a]'(by omega) :: z.drop (a + 1) := List.drop_eq_getElem_cons (by omega)
  have hsub : b - a = (b - (a + 1)) + 1 := by omega
  rw [h1, hsub, List.take_succ_cons]

private lemma slice_eq_nil {z : Bits} {a : Nat} : (z.drop a).take (a - a) = [] := by
  simp

private lemma split_loop_sim (z : Bits) :
    ∀ (remLen L : Nat) (s : State (verMachine.width z)) (t : Nat),
      z.length - L = remLen →
      L ≤ z.length →
      s.pc = L_SPLIT_LOOP → s.limit = 0 →
      s.reg 0 = BitVec.ofNat (verMachine.width z) z.length →
      s.reg 1 = BitVec.ofNat (verMachine.width z) 0 →
      s.reg 2 = BitVec.ofNat (verMachine.width z) 1 →
      s.reg 4 = BitVec.ofNat (verMachine.width z) L →
      (∀ i (hi : i < z.length), s.mem i = BitVec.ofNat (verMachine.width z) (z[i]'hi).toNat) →
      (∀ a, z.length ≤ a → s.mem a = BitVec.ofNat (verMachine.width z) 0) →
      5 * remLen + 15 ≤ t →
      match takeOnes (z.drop L) with
      | (k, false :: rest) =>
        if L + k ≤ rest.length then
          ∃ (sP : State (verMachine.width z)) (d : Nat),
            d ≤ 5 * remLen + 15 ∧
            run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) sP ∧
            sP.pc = L_PARSE ∧
            EvalInv z (L + k) sP (L + k + 1) (2 * (L + k) + 1) [] 2
              (fun bs => if bs = [] then some 1 else none) (fun _ => none)
        else
          ∃ out, run verProg t (fun _ => 0) s = some (false, out)
      | _ => ∃ out, run verProg t (fun _ => 0) s = some (false, out) := by
  intro remLen
  induction remLen with
  | zero =>
    intro L s t hrem hL hpc hlim hr0 hr1 hr2 hr4 hmem_lo hmem_hi ht
    have hLz : L = z.length := by omega
    rw [hLz, List.drop_length]
    simp only [takeOnes]
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hs21 : step verProg s = .go { s with pc := L_REJECT } := by
      rw [step_ifEq hpc rfl, hr4, hr0, hLz]; simp
    rw [run_step_go hs21]
    exact run_reject (by omega) rfl
  | succ remLen ih =>
    intro L s t hrem hL hpc hlim hr0 hr1 hr2 hr4 hmem_lo hmem_hi ht
    have hLlt : L < z.length := by omega
    have ⟨hw5, hlen_lt⟩ := ver_width_bounds z
    have hdrop : z.drop L = z[L]'hLlt :: z.drop (L + 1) := List.drop_eq_getElem_cons hLlt
    have hne : (s.reg 4 == s.reg 0) = false := by
      rw [hr4, hr0, bv_eq_iff_nat (by omega) (by omega)]
      simp [Nat.ne_of_lt hLlt]
    obtain ⟨t1, rfl⟩ : ∃ t1, t = t1 + 3 := ⟨t - 3, by omega⟩
    have hs21 : step verProg s = .go { s with pc := 22 } := by
      rw [step_ifEq hpc rfl, hne]; rfl
    have hL_toNat : (s.reg 4).toNat = L := by
      rw [hr4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let s23 : State (verMachine.width z) :=
      { s with pc := 23, reg := fun j => if j = 10 then BitVec.ofNat (verMachine.width z) (z[L]'hLlt).toNat else s.reg j }
    have hs22 : step verProg { s with pc := 22 } = .go s23 := by
      rw [step_load (s := { s with pc := 22 }) rfl rfl hlim]; simp [s23, hL_toNat, hmem_lo L hLlt]
    rw [hdrop]
    cases hb : z[L]'hLlt
    · -- Found separator `false` at index L!
      simp only [takeOnes, Nat.add_zero]
      have hs23 : step verProg s23 = .go { s23 with pc := 26 } := by
        rw [step_ifEq rfl rfl]; simp [s23, hb, hr1]
      have hlen_rest : (z.drop (L + 1)).length = z.length - (L + 1) := List.length_drop
      let s27 : State (verMachine.width z) :=
        { s23 with pc := 27, reg := fun j => if j = 3 then BitVec.ofNat (verMachine.width z) (2 * L) else s23.reg j }
      have hs26 : step verProg { s23 with pc := 26 } = .go s27 := by
        rw [step_add rfl rfl]; simp [s27, s23, hr4, bv_add_ofNat, show L + L = 2 * L by omega]
      let s28 : State (verMachine.width z) :=
        { s27 with pc := 28, reg := fun j => if j = 3 then BitVec.ofNat (verMachine.width z) (2 * L + 1) else s27.reg j }
      have hs27 : step verProg s27 = .go s28 := by
        rw [step_add rfl rfl]; simp [s28, s27, s23, hr2, bv_add_ofNat]
      have hult : (s28.reg 0).ult (s28.reg 3) = decide (z.length < 2 * L + 1) := by
        simp only [s28, s27, s23, show (0 : Nat) ≠ 3 by decide, show (0 : Nat) ≠ 10 by decide, ↓reduceIte, hr0]
        exact bv_ult_iff_nat (by omega) (by omega)
      by_cases hfit : L ≤ (z.drop (L + 1)).length
      · rw [if_pos hfit]
        have h2L : 2 * L + 1 ≤ z.length := by omega
        obtain ⟨t2, ht2⟩ : ∃ t2, t1 = t2 + 10 := ⟨t1 - 10, by omega⟩
        have hs28 : step verProg s28 = .go { s28 with pc := 29 } := by
          rw [step_ifLt (k := 28) rfl rfl, hult]; simp [show ¬ z.length < 2 * L + 1 by omega]
        let s30 : State (verMachine.width z) :=
          { s28 with pc := 30, reg := fun j => if j = 4 then BitVec.ofNat (verMachine.width z) (L + 1) else s28.reg j }
        have hs29 : step verProg { s28 with pc := 29 } = .go s30 := by
          rw [step_add rfl rfl]; simp [s30, s28, s27, s23, hr4, hr2, bv_add_ofNat]
        let s31 : State (verMachine.width z) :=
          { s30 with pc := 31, reg := fun j => if j = 5 then BitVec.ofNat (verMachine.width z) (2 * L + 1) else s30.reg j }
        have hs30 : step verProg s30 = .go s31 := by
          rw [step_copy rfl rfl]; simp [s31, s30, s28]
        let s32 : State (verMachine.width z) :=
          { s31 with pc := 32, reg := fun j => if j = 6 then BitVec.ofNat (verMachine.width z) z.length else s31.reg j }
        have hs31 : step verProg s31 = .go s32 := by
          rw [step_copy rfl rfl]; simp [s32, s31, s30, s28, s27, s23, hr0]
        let s33 : State (verMachine.width z) :=
          { s32 with pc := 33, reg := fun j => if j = 10 then BitVec.ofNat (verMachine.width z) 2 else s32.reg j }
        have hs32 : step verProg s32 = .go s33 := rfl
        let s34 : State (verMachine.width z) :=
          { s33 with pc := 34, reg := fun j => if j = 7 then BitVec.ofNat (verMachine.width z) (4 * z.length) else s33.reg j }
        have hs33 : step verProg s33 = .go s34 := by
          have hnge : ¬ verMachine.width z ≤ 2 % 2 ^ verMachine.width z := by
            have : 2 % 2 ^ verMachine.width z ≤ 2 := Nat.mod_le _ _
            omega
          have hshl := bv_shl_two (w := verMachine.width z) (a := z.length) (by omega)
          rw [step_shl rfl rfl]
          have h2eq : (BitVec.ofNat (verMachine.width z) 2).toNat = 2 := by
            simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          simp only [s34, s33, s32, s31, s30, s28, s27, s23,
                     show (0 : Nat) ≠ 10 by decide, show (0 : Nat) ≠ 6 by decide, show (0 : Nat) ≠ 5 by decide,
                     show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 3 by decide, ↓reduceIte, hr0]
          rw [if_neg (by rw [h2eq]; omega), hshl]
        let s35 : State (verMachine.width z) :=
          { s34 with pc := 35, reg := fun j => if j = 8 then BitVec.ofNat (verMachine.width z) 2 else s34.reg j }
        have hs34 : step verProg s34 = .go s35 := rfl
        let sP : State (verMachine.width z) := { s35 with pc := L_PARSE }
        have hs35 : step verProg s35 = .go sP := step_jump rfl rfl
        have hTrie0 : TrieInv z sP.mem 2 (fun bs => if bs = [] then some 1 else none) (fun _ => none) := by
          refine ⟨le_refl _, rfl, ?_, ?_, ?_, fun _ h => by simp at h, ?_, ?_, ?_⟩
          · intro bs u hu; split_ifs at hu with h0; simp at hu; omega
          · intro bs1 bs2 u h1 h2
            split_ifs at h1 with hb1 <;> split_ifs at h2 with hb2 <;> simp at h1 h2
            rw [hb1, hb2]
          · intro bs b h; simp at h
          · intro bs u b hu
            split_ifs at hu with hb0; simp at hu; subst hu
            change s.mem (4 * z.length + 4 * 1 + b.toNat) = _
            rw [hmem_hi _ (by omega)]
            simp
          · intro bs u hu
            split_ifs at hu with hb0; simp at hu; subst hu
            change s.mem (4 * z.length + 4 * 1 + 2) = _
            rw [hmem_hi _ (by omega)]
          · intro u hu k hk
            change s.mem (4 * z.length + 4 * u + k) = _
            rw [hmem_hi _ (by omega)]
        have hEval0 : EvalInv z L sP (L + 1) (2 * L + 1) [] 2
            (fun bs => if bs = [] then some 1 else none) (fun _ => none) := by
          refine ⟨hlim, h2L, le_refl _, by omega, le_refl _, h2L, by simp, by omega,
                  by simp [sP, s35, s34, s33, s32, s31, s30, s28, s27, s23, hr0],
                  by simp [sP, s35, s34, s33, s32, s31, s30, s28, s27, s23, hr1],
                  by simp [sP, s35, s34, s33, s32, s31, s30, s28, s27, s23, hr2],
                  by simp [sP, s35, s34, s33, s32, s31, s30, s28],
                  by simp [sP, s35, s34, s33, s32, s31, s30],
                  by simp [sP, s35, s34, s33, s32, s31],
                  by simp [sP, s35, s34, s33, s32],
                  by simp [sP, s35, s34],
                  by simp [sP, s35],
                  hmem_lo, fun j hj => by simp at hj, hTrie0⟩
        refine ⟨sP, 13, by omega, ?_, rfl, hEval0⟩
        have hteq : t1 + 3 - 13 = t2 := by omega
        rw [hteq, run_step_go hs21, run_step_go hs22, run_step_go hs23, ht2,
            run_step_go hs26, run_step_go hs27, run_step_go hs28, run_step_go hs29,
            run_step_go hs30, run_step_go hs31, run_step_go hs32, run_step_go hs33,
            run_step_go hs34, run_step_go hs35]
      · rw [if_neg hfit]
        have hlt_len : z.length < 2 * L + 1 := by omega
        obtain ⟨t2, ht2⟩ : ∃ t2, t1 = t2 + 3 := ⟨t1 - 3, by omega⟩
        have hs28 : step verProg s28 = .go { s28 with pc := L_REJECT } := by
          rw [step_ifLt rfl rfl, hult]; simp [hlt_len]
        rw [run_step_go hs21, run_step_go hs22, run_step_go hs23, ht2,
            run_step_go hs26, run_step_go hs27, run_step_go hs28]
        exact run_reject (by omega) rfl
    · -- Saw `true` at index L: increment L and loop!
      have hne0 : (BitVec.ofNat (verMachine.width z) 1 == BitVec.ofNat (verMachine.width z) 0) = false := by
        rw [bv_eq_iff_nat (by omega) (by omega)]; decide
      have hs23 : step verProg s23 = .go { s23 with pc := 24 } := by
        rw [step_ifEq rfl rfl]; simp [s23, hb, hr1, hne0]
      let s25 : State (verMachine.width z) :=
        { s23 with pc := 25, reg := fun j => if j = 4 then BitVec.ofNat (verMachine.width z) (L + 1) else s23.reg j }
      have hs24 : step verProg { s23 with pc := 24 } = .go s25 := by
        rw [step_add rfl rfl]; simp [s25, s23, hr4, hr2, bv_add_ofNat]
      let sNext : State (verMachine.width z) := { s25 with pc := L_SPLIT_LOOP }
      have hs25 : step verProg s25 = .go sNext := step_jump rfl rfl
      obtain ⟨t2, ht2⟩ : ∃ t2, t1 = t2 + 2 := ⟨t1 - 2, by omega⟩
      have hih := ih (L + 1) sNext t2 (by omega) (by omega) rfl hlim
        (by simp [sNext, s25, s23, hr0]) (by simp [sNext, s25, s23, hr1])
        (by simp [sNext, s25, s23, hr2]) (by simp [sNext, s25]) hmem_lo hmem_hi (by omega)
      simp only [takeOnes]
      rcases hto : takeOnes (z.drop (L + 1)) with ⟨k, tl⟩
      rw [hto] at hih
      rw [run_step_go hs21, run_step_go hs22, run_step_go hs23, ht2, run_step_go hs24, run_step_go hs25]
      rcases tl with _ | ⟨b', rest⟩
      · exact hih
      · cases b'
        · simp only at hih ⊢
          have hadd : L + (k + 1) = L + 1 + k := by omega
          rw [hadd]
          split_ifs at hih ⊢ with hfit
          · obtain ⟨sP, dRest, hdRest, hrunRest, hpcP, hEvalP⟩ := hih
            refine ⟨sP, 5 + dRest, by omega, ?_, hpcP, hEvalP⟩
            have hteq : t2 + 2 + 3 - (5 + dRest) = t2 - dRest := by omega
            rw [hteq]; exact hrunRest
          · exact hih
        · exact hih

/-- Advance `EvalInv` when `posX` increases without changing `stk`, `nextNode`, or `mem`. -/
private lemma evalInv_bump_posX {z : Bits} {L posX posX' posY : Nat} {s s' : State (verMachine.width z)}
    {stk : List Op} {nextNode : Nat} {nodeOf : Bits → Option Nat} {env : Bits → Option Bool}
    (hinv : EvalInv z L s posX posY stk nextNode nodeOf env)
    (hpos : posX ≤ posX') (hle : posX' ≤ 2 * L + 1)
    (hlim : s'.limit = 0) (hmem : s'.mem = s.mem)
    (hlow : ∀ j, j ≤ 8 → j ≠ 4 → s'.reg j = s.reg j)
    (hr4 : s'.reg 4 = BitVec.ofNat (verMachine.width z) posX') :
    EvalInv z L s' posX' posY stk nextNode nodeOf env := by
  refine ⟨hlim, hinv.endX_le, by have := hinv.posX_ge; omega, hle, hinv.posY_ge, hinv.posY_le,
          by have := hinv.stk_le; omega, by have := hinv.next_le; omega,
          (hlow 0 (by omega) (by omega)).trans hinv.r0_eq,
          (hlow 1 (by omega) (by omega)).trans hinv.r1_eq,
          (hlow 2 (by omega) (by omega)).trans hinv.r2_eq,
          (hlow 3 (by omega) (by omega)).trans hinv.r3_eq,
          hr4,
          (hlow 5 (by omega) (by omega)).trans hinv.r5_eq,
          (hlow 6 (by omega) (by omega)).trans hinv.r6_eq,
          (hlow 7 (by omega) (by omega)).trans hinv.r7_eq,
          (hlow 8 (by omega) (by omega)).trans hinv.r8_eq,
          by rw [hmem]; exact hinv.mem_bits,
          by rw [hmem]; exact hinv.mem_stk,
          by rw [hmem]; exact hinv.trie⟩

private lemma evalInv_pc {z : Bits} {L posX posY : Nat} {s : State (verMachine.width z)}
    {stk : List Op} {nextNode : Nat} {nodeOf : Bits → Option Nat} {env : Bits → Option Bool}
    (hinv : EvalInv z L s posX posY stk nextNode nodeOf env) (k : Nat) :
    EvalInv z L { s with pc := k } posX posY stk nextNode nodeOf env :=
  ⟨hinv.lim_eq, hinv.endX_le, hinv.posX_ge, hinv.posX_le, hinv.posY_ge, hinv.posY_le,
   hinv.stk_le, hinv.next_le, hinv.r0_eq, hinv.r1_eq, hinv.r2_eq, hinv.r3_eq, hinv.r4_eq,
   hinv.r5_eq, hinv.r6_eq, hinv.r7_eq, hinv.r8_eq, hinv.mem_bits, hinv.mem_stk, hinv.trie⟩

/-- Execute `k: ifEq 4 3 L_REJECT; k+1: load d 4; k+2: add 4 4 2` for `d ≥ 9`. -/
private lemma readBitX_eof {z : Bits} {L posX posY k t : Nat} {s : State (verMachine.width z)}
    {stk : List Op} {nextNode : Nat} {nodeOf : Bits → Option Nat} {env : Bits → Option Bool}
    (hinv : EvalInv z L s posX posY stk nextNode nodeOf env)
    (heof : posX = 2 * L + 1)
    (hpc : s.pc = k) (hi0 : verProg[k]? = some (.ifEq 4 3 L_REJECT))
    (ht : 2 ≤ t) :
    ∃ out, run verProg t (fun _ => 0) s = some (false, out) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have h1 : step verProg s = .go { s with pc := L_REJECT } := by
    rw [step_ifEq hpc hi0, hinv.r4_eq, hinv.r3_eq, heof]; simp
  rw [run_step_go h1]
  exact run_reject (by omega) rfl

private lemma readBitX_ok {z : Bits} {L posX posY k d t : Nat} {s : State (verMachine.width z)}
    {stk : List Op} {nextNode : Nat} {nodeOf : Bits → Option Nat} {env : Bits → Option Bool}
    (hinv : EvalInv z L s posX posY stk nextNode nodeOf env)
    (hlt : posX < 2 * L + 1)
    (hpc : s.pc = k)
    (hi0 : verProg[k]? = some (.ifEq 4 3 L_REJECT))
    (hi1 : verProg[k + 1]? = some (.load d 4))
    (hi2 : verProg[k + 2]? = some (.binary .add 4 4 2))
    (hd : 9 ≤ d)
    (ht : 3 ≤ t) :
    ∃ s' : State (verMachine.width z),
      run verProg t (fun _ => 0) s = run verProg (t - 3) (fun _ => 0) s' ∧
      s'.pc = k + 3 ∧
      s'.reg d = BitVec.ofNat (verMachine.width z) (z[posX]'(by have := hinv.endX_le; omega)).toNat ∧
      (∀ j, j ≠ d → j ≠ 4 → s'.reg j = s.reg j) ∧
      EvalInv z L s' (posX + 1) posY stk nextNode nodeOf env := by
  have ⟨_, hlen_lt⟩ := ver_width_bounds z
  have hz_lt : posX < z.length := by have := hinv.endX_le; omega
  have hne : (s.reg 4 == s.reg 3) = false := by
    have := hinv.endX_le
    rw [hinv.r4_eq, hinv.r3_eq, bv_eq_iff_nat (by omega) (by omega)]
    simp [Nat.ne_of_lt hlt]
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 3 := ⟨t - 3, by omega⟩
  have h1 : step verProg s = .go { s with pc := k + 1 } := by
    rw [step_ifEq hpc hi0, hne]; rfl
  have hpos_toNat : (s.reg 4).toNat = posX := by
    rw [hinv.r4_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let s1 : State (verMachine.width z) :=
    { s with pc := k + 2, reg := fun j => if j = d then BitVec.ofNat (verMachine.width z) (z[posX]'hz_lt).toNat else s.reg j }
  have h2 : step verProg { s with pc := k + 1 } = .go s1 := by
    rw [step_load (s := { s with pc := k + 1 }) rfl hi1 hinv.lim_eq]; simp [s1, hpos_toNat, hinv.mem_bits posX hz_lt]
  let s2 : State (verMachine.width z) :=
    { s1 with pc := k + 3, reg := fun j => if j = 4 then BitVec.ofNat (verMachine.width z) (posX + 1) else s1.reg j }
  have h3 : step verProg s1 = .go s2 := by
    rw [step_add rfl hi2]
    simp [s2, s1, show (4 : Nat) ≠ d by omega, show (2 : Nat) ≠ d by omega, hinv.r4_eq, hinv.r2_eq, bv_add_ofNat]
  refine ⟨s2, ?_, rfl, by simp [s2, s1, show d ≠ 4 by omega],
          fun j hjd hj4 => by simp [s2, s1, hjd, hj4],
          evalInv_bump_posX hinv (by omega) (by omega) hinv.lim_eq rfl
            (fun j hj hj4 => by simp [s2, s1, hj4, show j ≠ d by omega]) (by simp [s2])⟩
  rw [Nat.add_sub_cancel, run_step_go h1, run_step_go h2, run_step_go h3]

/-- Loop at `L_VAR_ONES` (`89..94`): counts leading `1`s until `0` (or rejects on EOF). -/
private lemma var_ones_sim (z : Bits) (L : Nat) :
    ∀ (remX posX posY len0 : Nat) (s : State (verMachine.width z))
      (stk : List Op) (nextNode : Nat) (nodeOf : Bits → Option Nat) (env : Bits → Option Bool) (t : Nat),
      2 * L + 1 - posX = remX →
      EvalInv z L s posX posY stk nextNode nodeOf env →
      s.pc = L_VAR_ONES →
      s.reg 11 = BitVec.ofNat (verMachine.width z) len0 →
      len0 + remX ≤ z.length →
      6 * remX + 5 ≤ t →
      match takeOnes ((z.drop posX).take (2 * L + 1 - posX)) with
      | (k, false :: _) =>
        ∃ (s95 : State (verMachine.width z)) (d : Nat),
          d ≤ 6 * k + 4 ∧
          run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) s95 ∧
          s95.pc = 95 ∧
          s95.reg 11 = BitVec.ofNat (verMachine.width z) (len0 + k) ∧
          posX + k + 1 ≤ 2 * L + 1 ∧
          EvalInv z L s95 (posX + k + 1) posY stk nextNode nodeOf env
      | _ => ∃ out, run verProg t (fun _ => 0) s = some (false, out) := by
  intro remX
  induction remX with
  | zero =>
    intro posX posY len0 s stk nextNode nodeOf env t hrem hinv hpc hr11 _ ht
    have heof : posX = 2 * L + 1 := by have := hinv.posX_le; omega
    rw [heof, Nat.sub_self, List.take_zero]
    simp only [takeOnes]
    exact readBitX_eof hinv heof hpc rfl (by omega)
  | succ remX ih =>
    intro posX posY len0 s stk nextNode nodeOf env t hrem hinv hpc hr11 hlen_bnd ht
    have hlt : posX < 2 * L + 1 := by omega
    have hz_lt : posX < z.length := by have := hinv.endX_le; omega
    have ⟨_, hlen_lt⟩ := ver_width_bounds z
    obtain ⟨s92, hrun92, hpc92, hr10_92, hreg92, hinv92⟩ :=
      readBitX_ok (t := t) hinv hlt hpc rfl rfl rfl (by omega) (by omega)
    rw [slice_eq_cons hlt hinv.endX_le]
    cases hb : z[posX]'hz_lt
    · -- Found `false`: jump 92 -> 95 (4 steps total)
      simp only [takeOnes, Nat.add_zero]
      obtain ⟨t', ht'⟩ : ∃ t', t - 3 = t' + 1 := ⟨t - 4, by omega⟩
      have hs92 : step verProg s92 = .go { s92 with pc := 95 } := by
        rw [step_ifEq hpc92 rfl, hr10_92, hinv92.r1_eq, hb]; simp
      refine ⟨{ s92 with pc := 95 }, 4, by omega, ?_, rfl,
              by simp [hreg92 11 (by decide) (by decide), hr11], by omega,
              evalInv_bump_posX hinv92 (le_refl _) (by omega) hinv92.lim_eq rfl (fun _ _ _ => rfl) hinv92.r4_eq⟩
      have hteq : t - 4 = t' := by omega
      rw [hrun92, ht', run_step_go hs92, hteq]
    · -- Found `true`: increment len and jump back to L_VAR_ONES (6 steps)
      have hne0 : (s92.reg 10 == s92.reg 1) = false := by
        rw [hr10_92, hinv92.r1_eq, hb, Bool.toNat_true, bv_eq_iff_nat (by omega) (by omega)]; decide
      obtain ⟨t', ht'⟩ : ∃ t', t - 3 = t' + 3 := ⟨t - 6, by omega⟩
      have hs92 : step verProg s92 = .go { s92 with pc := 93 } := by
        rw [step_ifEq hpc92 rfl, hne0]; rfl
      let s94 : State (verMachine.width z) :=
        { s92 with pc := 94, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) (len0 + 1) else s92.reg j }
      have hs93 : step verProg { s92 with pc := 93 } = .go s94 := by
        rw [step_add rfl rfl]
        simp [s94, hreg92 11 (by decide) (by decide), hr11, hinv92.r2_eq, bv_add_ofNat]
      let sNext : State (verMachine.width z) := { s94 with pc := L_VAR_ONES }
      have hs94 : step verProg s94 = .go sNext := step_jump rfl rfl
      have hinvNext : EvalInv z L sNext (posX + 1) posY stk nextNode nodeOf env :=
        evalInv_bump_posX hinv92 (le_refl _) (by omega) hinv92.lim_eq rfl
          (fun j hj _ => by simp [sNext, s94, show j ≠ 11 by omega]) (by simp [sNext, s94, hinv92.r4_eq])
      have hih := ih (posX + 1) posY (len0 + 1) sNext stk nextNode nodeOf env t'
        (by omega) hinvNext rfl (by simp [sNext, s94]) (by omega) (by omega)
      simp only [takeOnes]
      rcases hto : takeOnes ((z.drop (posX + 1)).take (2 * L + 1 - (posX + 1))) with ⟨k, tl⟩
      rw [hto] at hih
      rw [hrun92, ht', run_step_go hs92, run_step_go hs93, run_step_go hs94]
      rcases tl with _ | ⟨b', rest⟩
      · exact hih
      · cases b'
        · simp only at hih ⊢
          obtain ⟨s95, dRest, hdRest, hrunRest, hpc95, hr11_95, hle95, hinv95⟩ := hih
          refine ⟨s95, 6 + dRest, by omega, ?_, hpc95,
                  by rw [hr11_95]; congr 1; omega, by omega,
                  by simpa [show posX + 1 + k + 1 = posX + (k + 1) + 1 by omega] using hinv95⟩
          have hteq : t - (6 + dRest) = t' - dRest := by omega
          rw [hteq]; exact hrunRest
        · exact hih

private lemma trie_alloc_inv {z : Bits} {mem : Nat → BitVec (verMachine.width z)}
    {nextNode cur : Nat} {nodeOf : Bits → Option Nat} {env : Bits → Option Bool}
    {pfx : Bits} {bit : Bool}
    (hT : TrieInv z mem nextNode nodeOf env)
    (hnode : nodeOf pfx = some cur)
    (hch : nodeOf (pfx ++ [bit]) = none) :
    let addr := 4 * z.length + 4 * cur + bit.toNat
    let mem1 := fun a => if a = addr then BitVec.ofNat (verMachine.width z) nextNode else mem a
    let nodeOf1 := Function.update nodeOf (pfx ++ [bit]) (some nextNode)
    TrieInv z mem1 (nextNode + 1) nodeOf1 env := by
  intro addr mem1 nodeOf1
  have hcur_bnd := hT.node_bounds pfx cur hnode
  have hbit_le : bit.toNat ≤ 1 := by cases bit <;> decide
  refine ⟨by have := hT.next_ge; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne_nil : ([] : Bits) ≠ pfx ++ [bit] := by simp
    simp [nodeOf1, Function.update, hne_nil, hT.root_eq]
  · intro bs u hu
    by_cases hbe : bs = pfx ++ [bit]
    · subst hbe; simp [nodeOf1] at hu; subst hu; have := hT.next_ge; omega
    · simp [nodeOf1, Function.update, hbe] at hu
      have := hT.node_bounds bs u hu; omega
  · intro bs1 bs2 u h1 h2
    by_cases hb1 : bs1 = pfx ++ [bit] <;> by_cases hb2 : bs2 = pfx ++ [bit]
    · rw [hb1, hb2]
    · subst hb1; simp [nodeOf1] at h1; subst h1
      simp [nodeOf1, Function.update, hb2] at h2
      have := hT.node_bounds bs2 nextNode h2; omega
    · subst hb2; simp [nodeOf1] at h2; subst h2
      simp [nodeOf1, Function.update, hb1] at h1
      have := hT.node_bounds bs1 nextNode h1; omega
    · simp [nodeOf1, Function.update, hb1, hb2] at h1 h2
      exact hT.node_inj bs1 bs2 u h1 h2
  · intro bs b' hbs'
    by_cases hch_eq : bs ++ [b'] = pfx ++ [bit]
    · have hlen_eq : bs.length = pfx.length := by
        have := congr_arg List.length hch_eq; simp at this; omega
      obtain ⟨hbp, _⟩ := List.append_inj hch_eq hlen_eq
      rw [hbp]
      have hne : pfx ≠ pfx ++ [bit] := by intro h; have := congr_arg List.length h; simp at this
      simp [nodeOf1, hne, hnode]
    · simp only [nodeOf1, Function.update, hch_eq, ↓reduceIte] at hbs'
      have hpc := hT.prefix_closed bs b' hbs'
      by_cases hbe : bs = pfx ++ [bit]
      · simp [nodeOf1, hbe]
      · simp [nodeOf1, Function.update, hbe, hpc]
  · intro bs hbs
    by_cases hbe : bs = pfx ++ [bit]
    · subst hbe; simp [nodeOf1]
    · simp [nodeOf1, Function.update, hbe]; exact hT.env_dom bs hbs
  · intro bs u b' hu
    by_cases hbe : bs = pfx ++ [bit]
    · subst hbe; simp [nodeOf1] at hu; subst hu
      have hb'_le : b'.toNat ≤ 1 := by cases b' <;> decide
      have hne_addr : 4 * z.length + 4 * nextNode + b'.toNat ≠ addr := by dsimp [addr]; omega
      have hne_child : pfx ++ [bit] ++ [b'] ≠ pfx ++ [bit] := by
        intro heq; have := congr_arg List.length heq; simp at this
      have hnone : nodeOf (pfx ++ [bit] ++ [b']) = none := by
        cases hnc : nodeOf (pfx ++ [bit] ++ [b']) with
        | none => rfl
        | some u' =>
          have := hT.prefix_closed (pfx ++ [bit]) b' (by rw [hnc]; rfl)
          rw [hch] at this; simp at this
      simp only [mem1, hne_addr, ↓reduceIte, nodeOf1, Function.update_of_ne hne_child, hnone, Option.getD_none]
      exact hT.fresh_zero nextNode (le_refl _) b'.toNat (by omega)
    · simp [nodeOf1, Function.update, hbe] at hu
      by_cases hchild_eq : bs ++ [b'] = pfx ++ [bit]
      · have hlen_eq : bs.length = pfx.length := by
          have := congr_arg List.length hchild_eq; simp at this; omega
        obtain ⟨hbp, hb_eq⟩ := List.append_inj hchild_eq hlen_eq
        have hb' : b' = bit := by simpa using hb_eq
        rw [hbp] at hu
        have hu_eq : u = cur := by rw [hnode] at hu; exact (Option.some.inj hu).symm
        subst hb'; subst hu_eq
        simp [mem1, addr, nodeOf1, hbp]
      · have hb'_le : b'.toNat ≤ 1 := by cases b' <;> decide
        have hne_addr : 4 * z.length + 4 * u + b'.toNat ≠ addr := by
          intro heq; dsimp [addr] at heq
          have hu_eq : u = cur := by omega
          have hb_eq : b'.toNat = bit.toNat := by omega
          have hb_bool : b' = bit := by cases b' <;> cases bit <;> simp_all
          have hbs_eq : bs = pfx := hT.node_inj bs pfx cur (hu_eq ▸ hu) hnode
          exact hchild_eq (by rw [hbs_eq, hb_bool])
        simp [mem1, hne_addr, nodeOf1, Function.update, hchild_eq]
        exact hT.child_mem bs u b' hu
  · intro bs u hu
    have hne_addr : 4 * z.length + 4 * u + 2 ≠ addr := by dsimp [addr]; omega
    by_cases hbe : bs = pfx ++ [bit]
    · subst hbe; simp [nodeOf1] at hu; subst hu
      have henv_none : env (pfx ++ [bit]) = none := by
        cases he : env (pfx ++ [bit]) with
        | none => rfl
        | some _ => have := hT.env_dom (pfx ++ [bit]) (by simp [he]); rw [hch] at this; simp at this
      simp [mem1, hne_addr, henv_none]
      exact hT.fresh_zero nextNode (le_refl _) 2 (by omega)
    · simp [nodeOf1, Function.update, hbe] at hu
      simp [mem1, hne_addr]
      exact hT.val_mem bs u hu
  · intro u hu k hk
    have hne_addr : 4 * z.length + 4 * u + k ≠ addr := by dsimp [addr]; omega
    simp [mem1, hne_addr]
    exact hT.fresh_zero u (by omega) k hk

/-- Loop at `L_TRIE_LOOP` (`101..116`): walks/allocates `len` bits of `x` in the binary trie. -/
private lemma trie_walk_sim (z : Bits) (L : Nat) :
    ∀ (len posX posY cur : Nat) (pfx : Bits) (s : State (verMachine.width z))
      (stk : List Op) (nextNode : Nat) (nodeOf : Bits → Option Nat) (env : Bits → Option Bool) (t : Nat),
      EvalInv z L s posX posY stk nextNode nodeOf env →
      s.pc = L_TRIE_LOOP →
      s.reg 11 = BitVec.ofNat (verMachine.width z) len →
      s.reg 12 = BitVec.ofNat (verMachine.width z) cur →
      nodeOf pfx = some cur →
      len ≤ z.length →
      16 * min len (2 * L + 1 - posX) + 5 ≤ t →
      if len ≤ 2 * L + 1 - posX then
        ∃ (sL : State (verMachine.width z)) (d nextNode' cur' : Nat) (nodeOf' : Bits → Option Nat),
          d ≤ 16 * len + 1 ∧
          run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) sL ∧
          sL.pc = L_VAR_LEAF ∧
          sL.reg 12 = BitVec.ofNat (verMachine.width z) cur' ∧
          nodeOf' (pfx ++ (z.drop posX).take len) = some cur' ∧
          EvalInv z L sL (posX + len) posY stk nextNode' nodeOf' env
      else
        ∃ out, run verProg t (fun _ => 0) s = some (false, out) := by
  intro len
  induction len with
  | zero =>
    intro posX posY cur pfx s stk nextNode nodeOf env t hinv hpc hr11 hr12 hnode _ ht
    rw [if_pos (Nat.zero_le _)]
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hs101 : step verProg s = .go { s with pc := L_VAR_LEAF } := by
      rw [step_ifEq hpc rfl, hr11, hinv.r1_eq]; simp
    refine ⟨{ s with pc := L_VAR_LEAF }, 1, nextNode, cur, nodeOf, by omega, ?_, rfl,
            hr12, by simpa using hnode, by simpa using evalInv_pc hinv L_VAR_LEAF⟩
    rw [Nat.add_sub_cancel, run_step_go hs101]
  | succ len ih =>
    intro posX posY cur pfx s stk nextNode nodeOf env t hinv hpc hr11 hr12 hnode hlen_z ht
    have ⟨hw5, hlen_lt⟩ := ver_width_bounds z
    have hlen_ne0 : (s.reg 11 == s.reg 1) = false := by
      rw [hr11, hinv.r1_eq, bv_eq_iff_nat (by omega) (by omega)]; simp
    obtain ⟨t1, rfl⟩ : ∃ t1, t = t1 + 1 := ⟨t - 1, by omega⟩
    have hs101 : step verProg s = .go { s with pc := 102 } := by
      rw [step_ifEq hpc rfl, hlen_ne0]; rfl
    by_cases heof : posX = 2 * L + 1
    · rw [if_neg (by omega)]
      rw [run_step_go hs101]
      exact readBitX_eof (evalInv_pc hinv 102) heof rfl rfl (by omega)
    · have hlt : posX < 2 * L + 1 := by have := hinv.posX_le; omega
      have hz_lt : posX < z.length := by have := hinv.endX_le; omega
      obtain ⟨s105, hrun105, hpc105, hr10_105, hreg105, hinv105⟩ :=
        readBitX_ok (t := t1) (evalInv_pc hinv 102) hlt rfl rfl rfl rfl (by omega) (by omega)
      have hcur_bnd := hinv.trie.node_bounds pfx cur hnode
      have hnext_bnd : nextNode ≤ z.length + 2 := by
        have := hinv.next_le; have := hinv.posX_le; have := hinv.endX_le; omega
      have h4cur_lt : 4 * z.length + 4 * cur + (z[posX]'hz_lt).toNat < 2 ^ verMachine.width z := by
        have : (z[posX]'hz_lt).toNat ≤ 1 := by cases z[posX]'hz_lt <;> decide
        omega
      let addr := 4 * z.length + 4 * cur + (z[posX]'hz_lt).toNat
      have hr12_105 : s105.reg 12 = BitVec.ofNat (verMachine.width z) cur := by
        rw [hreg105 12 (by decide) (by decide)]; exact hr12
      have hr11_105 : s105.reg 11 = BitVec.ofNat (verMachine.width z) (len + 1) := by
        rw [hreg105 11 (by decide) (by decide)]; exact hr11
      -- Steps 105..109: compute addr and load child := mem[addr]
      let s106 : State (verMachine.width z) := { s105 with pc := 106, reg := fun j => if j = 13 then BitVec.ofNat (verMachine.width z) 2 else s105.reg j }
      have hs105 : step verProg s105 = .go s106 := by rw [step_lit hpc105 rfl]
      let s107 : State (verMachine.width z) := { s106 with pc := 107, reg := fun j => if j = 13 then BitVec.ofNat (verMachine.width z) (4 * cur) else s106.reg j }
      have hs106 : step verProg s106 = .go s107 := by
        have hshl := bv_shl_two (w := verMachine.width z) (a := cur) (by omega)
        have h2eq : (BitVec.ofNat (verMachine.width z) 2).toNat = 2 := by
          simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [step_shl rfl rfl]
        simp only [s107, s106, show (12 : Nat) ≠ 13 by decide, ↓reduceIte, hr12_105]
        rw [if_neg (by rw [h2eq]; omega), hshl]
      let s108 : State (verMachine.width z) := { s107 with pc := 108, reg := fun j => if j = 13 then BitVec.ofNat (verMachine.width z) (4 * z.length + 4 * cur) else s107.reg j }
      have hs107 : step verProg s107 = .go s108 := by
        rw [step_add rfl rfl]
        simp [s108, s107, s106, hinv105.r7_eq, bv_add_ofNat]
      let s109 : State (verMachine.width z) := { s108 with pc := 109, reg := fun j => if j = 13 then BitVec.ofNat (verMachine.width z) addr else s108.reg j }
      have hs108 : step verProg s108 = .go s109 := by
        rw [step_add rfl rfl]
        simp [s109, s108, s107, s106, hr10_105, bv_add_ofNat, addr]
      let bit := z[posX]'hz_lt
      have hchild_mem : s109.mem addr = BitVec.ofNat (verMachine.width z) ((nodeOf (pfx ++ [bit])).getD 0) :=
        hinv105.trie.child_mem pfx cur bit hnode
      let s110 : State (verMachine.width z) :=
        { s109 with pc := 110, reg := fun j => if j = 12 then BitVec.ofNat (verMachine.width z) ((nodeOf (pfx ++ [bit])).getD 0) else s109.reg j }
      have hs109 : step verProg s109 = .go s110 := by
        have ha_toNat : (s109.reg 13).toNat = addr := by
          change (BitVec.ofNat (verMachine.width z) addr).toNat = addr
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4cur_lt]
        rw [step_load (k := 109) (s := s109) rfl rfl hinv105.lim_eq, ha_toNat, hchild_mem]
      -- Now branch on whether `nodeOf (pfx ++ [bit])` is `none` (allocate!) or `some child`!
      have hbranch : ∃ (sNext : State (verMachine.width z)) (db nextNode1 cur1 : Nat) (nodeOf1 : Bits → Option Nat),
          db ≤ 7 ∧
          run verProg (t1 - 8) (fun _ => 0) s110 = run verProg (t1 - 8 - db) (fun _ => 0) sNext ∧
          sNext.pc = L_TRIE_LOOP ∧
          sNext.reg 11 = BitVec.ofNat (verMachine.width z) len ∧
          sNext.reg 12 = BitVec.ofNat (verMachine.width z) cur1 ∧
          nodeOf1 (pfx ++ [bit]) = some cur1 ∧
          EvalInv z L sNext (posX + 1) posY stk nextNode1 nodeOf1 env := by
        cases hch : nodeOf (pfx ++ [bit]) with
        | none =>
          -- Allocate `nextNode`: 110 -> 112 -> 113 -> 114 -> 115 -> 116 -> L_TRIE_LOOP (6 steps)
          obtain ⟨t', ht'⟩ : ∃ t', t1 - 8 = t' + 6 := ⟨t1 - 14, by omega⟩
          have hs110 : step verProg s110 = .go { s110 with pc := 112 } := by
            rw [step_ifEq rfl rfl]; simp [s110, s109, s108, s107, s106, hch, hinv105.r1_eq]
          let s113 : State (verMachine.width z) :=
            { s110 with pc := 113, reg := fun j => if j = 12 then BitVec.ofNat (verMachine.width z) nextNode else s110.reg j }
          have hs112 : step verProg { s110 with pc := 112 } = .go s113 := by
            rw [step_copy rfl rfl]; simp [s113, s110, s109, s108, s107, s106, hinv105.r8_eq]
          let mem1 : Nat → BitVec (verMachine.width z) :=
            fun a => if a = addr then BitVec.ofNat (verMachine.width z) nextNode else s113.mem a
          let s114 : State (verMachine.width z) := { s113 with pc := 114, mem := mem1 }
          have hs113 : step verProg s113 = .go s114 := by
            have ha_toNat : (s113.reg 13).toNat = addr := by
              change (BitVec.ofNat (verMachine.width z) addr).toNat = addr
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4cur_lt]
            rw [step_store (k := 113) (s := s113) rfl rfl hinv105.lim_eq, ha_toNat]
            simp [s114, mem1, s113, s110, s109, s108, s107, s106, hinv105.r8_eq]
          let s115 : State (verMachine.width z) :=
            { s114 with pc := 115, reg := fun j => if j = 8 then BitVec.ofNat (verMachine.width z) (nextNode + 1) else s114.reg j }
          have hs114 : step verProg s114 = .go s115 := by
            rw [step_add rfl rfl]
            simp [s115, s114, s113, s110, s109, s108, s107, s106, hinv105.r8_eq, hinv105.r2_eq, bv_add_ofNat]
          let s116 : State (verMachine.width z) :=
            { s115 with pc := 116, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) len else s115.reg j }
          have hs115 : step verProg s115 = .go s116 := by
            rw [step_sub rfl rfl]
            simp [s116, s115, s114, s113, s110, s109, s108, s107, s106, hr11_105, hinv105.r2_eq,
                  bv_sub_ofNat (by omega : 1 ≤ len + 1)]
          let sNext : State (verMachine.width z) := { s116 with pc := L_TRIE_LOOP }
          have hs116 : step verProg s116 = .go sNext := step_jump rfl rfl
          let nodeOf1 : Bits → Option Nat := Function.update nodeOf (pfx ++ [bit]) (some nextNode)
          have hTrie1 : TrieInv z mem1 (nextNode + 1) nodeOf1 env := trie_alloc_inv hinv105.trie hnode hch
          have hEval1 : EvalInv z L sNext (posX + 1) posY stk (nextNode + 1) nodeOf1 env := by
            have haddr_hi : 4 * z.length + 4 ≤ addr := by dsimp [addr]; omega
            refine ⟨hinv105.lim_eq, hinv105.endX_le, hinv105.posX_ge, hinv105.posX_le,
                    hinv105.posY_ge, hinv105.posY_le, hinv105.stk_le,
                    by have := hinv.next_le; have := hinv.posX_ge; omega,
                    by simp [sNext, s116, s115, s114, s113, s110, s109, s108, s107, s106, hinv105.r0_eq],
                    by simp [sNext, s116, s115, s114, s113, s110, s109, s108, s107, s106, hinv105.r1_eq],
                    by simp [sNext, s116, s115, s114, s113, s110, s109, s108, s107, s106, hinv105.r2_eq],
                    by simp [sNext, s116, s115, s114, s113, s110, s109, s108, s107, s106, hinv105.r3_eq],
                    by simp [sNext, s116, s115, s114, s113, s110, s109, s108, s107, s106, hinv105.r4_eq],
                    by simp [sNext, s116, s115, s114, s113, s110, s109, s108, s107, s106, hinv105.r5_eq],
                    by simp [sNext, s116, s115, s114, s113, s110, s109, s108, s107, s106, hinv105.r6_eq],
                    by simp [sNext, s116, s115, s114, s113, s110, s109, s108, s107, s106, hinv105.r7_eq],
                    by simp [sNext, s116, s115],
                    fun i hi => by change mem1 i = _; simp [mem1, s113, s110, s109, s108, s107, s106, show i ≠ addr by omega, hinv105.mem_bits i hi],
                    fun j hj => by
                      have hstk_le := hinv105.stk_le; have hpx := hinv105.posX_le; have hend := hinv105.endX_le
                      change mem1 (z.length + j) = _
                      simp [mem1, s113, s110, s109, s108, s107, s106, show z.length + j ≠ addr by omega, hinv105.mem_stk j hj],
                    hTrie1⟩
          refine ⟨sNext, 6, nextNode + 1, nextNode, nodeOf1, by omega, ?_, rfl,
                  by simp [sNext, s116], by simp [sNext, s116, s115, s114, s113],
                  by simp [nodeOf1], hEval1⟩
          rw [ht', Nat.add_sub_cancel, run_step_go hs110, run_step_go hs112, run_step_go hs113,
              run_step_go hs114, run_step_go hs115, run_step_go hs116]
        | some child =>
          -- Existing child: 110 -> 111 -> 115 -> 116 -> L_TRIE_LOOP (4 steps)
          have hch_bnd := hinv105.trie.node_bounds (pfx ++ [bit]) child hch
          have hch_ne0 : (s110.reg 12 == s110.reg 1) = false := by
            simp only [s110, s109, s108, s107, s106, show (1 : Nat) ≠ 12 by decide, show (1 : Nat) ≠ 13 by decide,
                       ↓reduceIte, hch, Option.getD_some, hinv105.r1_eq]
            rw [bv_eq_iff_nat (by omega) (by omega)]; simp [show child ≠ 0 by omega]
          obtain ⟨t', ht'⟩ : ∃ t', t1 - 8 = t' + 4 := ⟨t1 - 12, by omega⟩
          have hs110 : step verProg s110 = .go { s110 with pc := 111 } := by
            rw [step_ifEq rfl rfl, hch_ne0]; rfl
          have hs111 : step verProg { s110 with pc := 111 } = .go { s110 with pc := 115 } := step_jump rfl rfl
          let s116 : State (verMachine.width z) :=
            { s110 with pc := 116, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) len else s110.reg j }
          have hs115 : step verProg { s110 with pc := 115 } = .go s116 := by
            rw [step_sub rfl rfl]
            simp [s116, s110, s109, s108, s107, s106, hr11_105, hinv105.r2_eq,
                  bv_sub_ofNat (by omega : 1 ≤ len + 1)]
          let sNext : State (verMachine.width z) := { s116 with pc := L_TRIE_LOOP }
          have hs116 : step verProg s116 = .go sNext := step_jump rfl rfl
          have hEval1 : EvalInv z L sNext (posX + 1) posY stk nextNode nodeOf env :=
            evalInv_bump_posX hinv105 (le_refl _) (by omega) hinv105.lim_eq rfl
              (fun j hj _ => by simp [sNext, s116, s110, s109, s108, s107, s106, show j ≠ 11 by omega, show j ≠ 12 by omega, show j ≠ 13 by omega])
              (by simp [sNext, s116, s110, s109, s108, s107, s106, hinv105.r4_eq])
          refine ⟨sNext, 4, nextNode, child, nodeOf, by omega, ?_, rfl,
                  by simp [sNext, s116], by simp [sNext, s116, s110, hch], hch, hEval1⟩
          rw [ht', Nat.add_sub_cancel, run_step_go hs110, run_step_go hs111, run_step_go hs115, run_step_go hs116]
      obtain ⟨sNext, db, nextNode1, cur1, nodeOf1, hdb, hrunB, hpcN, hr11N, hr12N, hnode1, hinv1⟩ := hbranch
      have hpre : run verProg (t1 + 1) (fun _ => 0) s = run verProg (t1 - 8 - db) (fun _ => 0) sNext := by
        rw [run_step_go hs101, hrun105]
        have ht1' : t1 - 3 = (t1 - 8) + 5 := by omega
        rw [ht1', run_step_go hs105, run_step_go hs106, run_step_go hs107, run_step_go hs108, run_step_go hs109, hrunB]
      have hih := ih (posX + 1) posY cur1 (pfx ++ [bit]) sNext stk nextNode1 nodeOf1 env (t1 - 8 - db)
        hinv1 hpcN hr11N hr12N hnode1 (by omega) (by omega)
      by_cases hfit : len + 1 ≤ 2 * L + 1 - posX
      · rw [if_pos hfit]
        rw [if_pos (by omega)] at hih
        obtain ⟨sL, dRest, nextNode', cur', nodeOf', hdRest, hrunRest, hpcL, hr12L, hnode', hinv'⟩ := hih
        have htake_eq : (z.drop posX).take (len + 1) = bit :: (z.drop (posX + 1)).take len := by
          rw [List.drop_eq_getElem_cons hz_lt, List.take_succ_cons]
        refine ⟨sL, 9 + db + dRest, nextNode', cur', nodeOf', by omega, ?_, hpcL, hr12L,
                by rw [htake_eq, show pfx ++ bit :: (z.drop (posX + 1)).take len = (pfx ++ [bit]) ++ (z.drop (posX + 1)).take len by simp]; exact hnode',
                by simpa [show posX + 1 + len = posX + (len + 1) by omega] using hinv'⟩
        have hteq : t1 + 1 - (9 + db + dRest) = t1 - 8 - db - dRest := by omega
        rw [hpre, hrunRest, hteq]
      · rw [if_neg hfit]
        rw [if_neg (by omega)] at hih
        rw [hpre]; exact hih

/-- `L_VAR_LEAF` (`117..130`): read witness bit `yBit` at `posY`, check/store at `4*N + 4*cur + 2`, jump to `L_REDUCE`. -/
private lemma var_leaf_sim {z : Bits} {L posX posY cur nextNode t : Nat}
    {bs : Bits} {s : State (verMachine.width z)}
    {stk : List Op} {nodeOf : Bits → Option Nat} {env : Bits → Option Bool}
    (hinv : EvalInv z L s posX posY stk nextNode nodeOf env)
    (hpc : s.pc = L_VAR_LEAF)
    (hr12 : s.reg 12 = BitVec.ofNat (verMachine.width z) cur)
    (hnode : nodeOf bs = some cur)
    (ht : 15 ≤ t) :
    match z.drop posY with
    | [] => ∃ out, run verProg t (fun _ => 0) s = some (false, out)
    | yb :: _ =>
      match env bs with
      | none =>
        ∃ (sR : State (verMachine.width z)) (d : Nat),
          d ≤ 12 ∧
          run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) sR ∧
          sR.pc = L_REDUCE ∧
          sR.reg 9 = BitVec.ofNat (verMachine.width z) yb.toNat ∧
          EvalInv z L sR posX (posY + 1) stk nextNode nodeOf (Function.update env bs (some yb))
      | some old =>
        if old = yb then
          ∃ (sR : State (verMachine.width z)) (d : Nat),
            d ≤ 11 ∧
            run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) sR ∧
            sR.pc = L_REDUCE ∧
            sR.reg 9 = BitVec.ofNat (verMachine.width z) yb.toNat ∧
            EvalInv z L sR posX (posY + 1) stk nextNode nodeOf env
        else
          ∃ out, run verProg t (fun _ => 0) s = some (false, out) := by
  have ⟨hw5, hlen_lt⟩ := ver_width_bounds z
  by_cases heof : posY = z.length
  · rw [heof, List.drop_length]
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hs117 : step verProg s = .go { s with pc := L_REJECT } := by
      rw [step_ifEq hpc rfl, hinv.r5_eq, hinv.r0_eq, heof]; simp
    rw [run_step_go hs117]; exact run_reject (by omega) rfl
  · have hlt : posY < z.length := by have := hinv.posY_le; omega
    rw [List.drop_eq_getElem_cons hlt]; dsimp only
    let yb := z[posY]'hlt
    have hcur_bnd := hinv.trie.node_bounds bs cur hnode
    have hnext_bnd : nextNode ≤ z.length + 2 := by
      have := hinv.next_le; have := hinv.posX_le; have := hinv.endX_le; omega
    let valAddr := 4 * z.length + 4 * cur + 2
    have hva_lt : valAddr < 2 ^ verMachine.width z := by dsimp [valAddr]; omega
    have hne_y : (s.reg 5 == s.reg 0) = false := by
      rw [hinv.r5_eq, hinv.r0_eq, bv_eq_iff_nat (by omega) (by omega)]
      simp [Nat.ne_of_lt hlt]
    have hs117 : step verProg s = .go { s with pc := 118 } := by
      rw [step_ifEq hpc rfl, hne_y]; rfl
    have hy_toNat : (s.reg 5).toNat = posY := by
      rw [hinv.r5_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    let s119 : State (verMachine.width z) :=
      { s with pc := 119, reg := fun j => if j = 9 then BitVec.ofNat (verMachine.width z) yb.toNat else s.reg j }
    have hs118 : step verProg { s with pc := 118 } = .go s119 := by
      rw [step_load (s := { s with pc := 118 }) rfl rfl hinv.lim_eq]; simp [s119, hy_toNat, hinv.mem_bits posY hlt, yb]
    let s120 : State (verMachine.width z) :=
      { s119 with pc := 120, reg := fun j => if j = 5 then BitVec.ofNat (verMachine.width z) (posY + 1) else s119.reg j }
    have hs119 : step verProg s119 = .go s120 := by
      rw [step_add rfl rfl]; simp [s120, s119, hinv.r5_eq, hinv.r2_eq, bv_add_ofNat]
    let s121 : State (verMachine.width z) :=
      { s120 with pc := 121, reg := fun j => if j = 13 then BitVec.ofNat (verMachine.width z) 2 else s120.reg j }
    have hs120 : step verProg s120 = .go s121 := rfl
    let s122 : State (verMachine.width z) :=
      { s121 with pc := 122, reg := fun j => if j = 14 then BitVec.ofNat (verMachine.width z) (4 * cur) else s121.reg j }
    have hs121 : step verProg s121 = .go s122 := by
      have hshl := bv_shl_two (w := verMachine.width z) (a := cur) (by omega)
      have h2eq : (BitVec.ofNat (verMachine.width z) 2).toNat = 2 := by
        simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [step_shl rfl rfl]
      simp only [s122, s121, s120, s119, show (12 : Nat) ≠ 13 by decide, show (12 : Nat) ≠ 5 by decide,
                 show (12 : Nat) ≠ 9 by decide, ↓reduceIte, hr12]
      rw [if_neg (by rw [h2eq]; omega), hshl]
    let s123 : State (verMachine.width z) :=
      { s122 with pc := 123, reg := fun j => if j = 14 then BitVec.ofNat (verMachine.width z) (4 * z.length + 4 * cur) else s122.reg j }
    have hs122 : step verProg s122 = .go s123 := by
      rw [step_add rfl rfl]; simp [s123, s122, s121, s120, s119, hinv.r7_eq, bv_add_ofNat]
    let s124 : State (verMachine.width z) :=
      { s123 with pc := 124, reg := fun j => if j = 14 then BitVec.ofNat (verMachine.width z) valAddr else s123.reg j }
    have hs123 : step verProg s123 = .go s124 := by
      rw [step_add rfl rfl]; simp [s124, s123, s122, s121, bv_add_ofNat, valAddr]
    let storedCode : Nat := match env bs with | none => 0 | some false => 1 | some true => 2
    have hval_mem : s124.mem valAddr = BitVec.ofNat (verMachine.width z) storedCode :=
      hinv.trie.val_mem bs cur hnode
    let s125 : State (verMachine.width z) :=
      { s124 with pc := 125, reg := fun j => if j = 15 then BitVec.ofNat (verMachine.width z) storedCode else s124.reg j }
    have hs124 : step verProg s124 = .go s125 := by
      have hva_toNat : (s124.reg 14).toNat = valAddr := by
        change (BitVec.ofNat (verMachine.width z) valAddr).toNat = valAddr
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hva_lt]
      rw [step_load (k := 124) (s := s124) rfl rfl hinv.lim_eq, hva_toNat, hval_mem]
    let s126 : State (verMachine.width z) :=
      { s125 with pc := 126, reg := fun j => if j = 10 then BitVec.ofNat (verMachine.width z) (yb.toNat + 1) else s125.reg j }
    have hs125 : step verProg s125 = .go s126 := by
      rw [step_add rfl rfl]; simp [s126, s125, s124, s123, s122, s121, s120, s119, hinv.r2_eq, bv_add_ofNat]
    obtain ⟨t9, ht9⟩ : ∃ t9, t = t9 + 9 := ⟨t - 9, by omega⟩
    have hpre : run verProg t (fun _ => 0) s = run verProg t9 (fun _ => 0) s126 := by
      rw [ht9, run_step_go hs117, run_step_go hs118, run_step_go hs119, run_step_go hs120,
          run_step_go hs121, run_step_go hs122, run_step_go hs123, run_step_go hs124, run_step_go hs125]
    cases he : env bs with
    | none =>
      have hsc0 : storedCode = 0 := by simp [storedCode, he]
      obtain ⟨t', ht'⟩ : ∃ t', t9 = t' + 3 := ⟨t9 - 3, by omega⟩
      have hs126 : step verProg s126 = .go { s126 with pc := 129 } := by
        rw [step_ifEq rfl rfl]; simp [s126, s125, s124, s123, s122, s121, s120, s119, hsc0, hinv.r1_eq]
      let mem1 : Nat → BitVec (verMachine.width z) :=
        fun a => if a = valAddr then BitVec.ofNat (verMachine.width z) (yb.toNat + 1) else s126.mem a
      let s130 : State (verMachine.width z) := { s126 with pc := 130, mem := mem1 }
      have hs129 : step verProg { s126 with pc := 129 } = .go s130 := by
        have hva_toNat : (s126.reg 14).toNat = valAddr := by
          change (BitVec.ofNat (verMachine.width z) valAddr).toNat = valAddr
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hva_lt]
        rw [step_store (k := 129) (s := { s126 with pc := 129 }) rfl rfl hinv.lim_eq]
        have hva' : ({ s126 with pc := 129 }.reg 14).toNat = valAddr := hva_toNat
        rw [hva']; simp [s130, mem1, s126]
      let sR : State (verMachine.width z) := { s130 with pc := L_REDUCE }
      have hs130 : step verProg s130 = .go sR := step_jump rfl rfl
      have hTrie1 : TrieInv z mem1 nextNode nodeOf (Function.update env bs (some yb)) := by
        have hT := hinv.trie
        refine ⟨hT.next_ge, hT.root_eq, hT.node_bounds, hT.node_inj, hT.prefix_closed, ?_, ?_, ?_, ?_⟩
        · intro bs' hbs'
          by_cases hbe : bs' = bs
          · subst hbe; simp [hnode]
          · simp only [Function.update, hbe, ↓reduceIte] at hbs'; exact hT.env_dom bs' hbs'
        · intro bs' u b' hu
          have hne : 4 * z.length + 4 * u + b'.toNat ≠ valAddr := by
            dsimp [valAddr]; have : b'.toNat ≤ 1 := by cases b' <;> decide
            omega
          simp [mem1, hne]; exact hT.child_mem bs' u b' hu
        · intro bs' u hu
          by_cases hbe : bs' = bs
          · subst hbe
            have hu_eq : u = cur := by rw [hnode] at hu; exact (Option.some.inj hu).symm
            subst hu_eq
            simp only [mem1, valAddr, ↓reduceIte, Function.update_self]
            cases yb <;> rfl
          · have hne_u : u ≠ cur := fun heq => hbe (hT.node_inj bs' bs cur (heq ▸ hu) hnode)
            have hne : 4 * z.length + 4 * u + 2 ≠ valAddr := by dsimp [valAddr]; omega
            simp [mem1, hne, Function.update, hbe]; exact hT.val_mem bs' u hu
        · intro u hu k hk
          have hne : 4 * z.length + 4 * u + k ≠ valAddr := by dsimp [valAddr]; omega
          simp [mem1, hne]; exact hT.fresh_zero u hu k hk
      have hEval1 : EvalInv z L sR posX (posY + 1) stk nextNode nodeOf (Function.update env bs (some yb)) := by
        have hva_hi : 4 * z.length + 4 ≤ valAddr := by dsimp [valAddr]; omega
        refine ⟨hinv.lim_eq, hinv.endX_le, hinv.posX_ge, hinv.posX_le, by have := hinv.posY_ge; omega, by omega,
                hinv.stk_le, hinv.next_le,
                by simp [sR, s130, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r0_eq],
                by simp [sR, s130, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r1_eq],
                by simp [sR, s130, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r2_eq],
                by simp [sR, s130, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r3_eq],
                by simp [sR, s130, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r4_eq],
                by simp [sR, s130, s126, s125, s124, s123, s122, s121, s120],
                by simp [sR, s130, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r6_eq],
                by simp [sR, s130, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r7_eq],
                by simp [sR, s130, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r8_eq],
                fun i hi => by change mem1 i = _; simp [mem1, s126, s125, s124, s123, s122, s121, s120, s119, show i ≠ valAddr by omega, hinv.mem_bits i hi],
                fun j hj => by
                  have hstk := hinv.stk_le; have hpx := hinv.posX_le; have hend := hinv.endX_le
                  change mem1 (z.length + j) = _
                  simp [mem1, s126, s125, s124, s123, s122, s121, s120, s119, show z.length + j ≠ valAddr by omega, hinv.mem_stk j hj],
                hTrie1⟩
      refine ⟨sR, 12, by omega, ?_, rfl, rfl, hEval1⟩
      have hteq : t - 12 = t' := by omega
      rw [hpre, ht', run_step_go hs126, run_step_go hs129, run_step_go hs130, hteq]
    | some old =>
      dsimp only
      have hsc_eq : storedCode = old.toNat + 1 := by simp only [storedCode, he]; cases old <;> rfl
      have hsc_ne0 : (s126.reg 15 == s126.reg 1) = false := by
        simp only [s126, s125, s124, s123, s122, s121, s120, s119, show (15 : Nat) ≠ 10 by decide,
                   show (1 : Nat) ≠ 10 by decide, show (1 : Nat) ≠ 15 by decide, show (1 : Nat) ≠ 14 by decide,
                   show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 5 by decide, show (1 : Nat) ≠ 9 by decide,
                   ↓reduceIte, hinv.r1_eq, hsc_eq]
        rw [bv_eq_iff_nat (by cases old <;> simp <;> omega) (by omega)]
        cases old <;> decide
      have hs126 : step verProg s126 = .go { s126 with pc := 127 } := by
        rw [step_ifEq rfl rfl, hsc_ne0]; rfl
      have heq_cmp : (s126.reg 15 == s126.reg 10) = decide (old = yb) := by
        simp only [s126, s125, show (15 : Nat) ≠ 10 by decide, ↓reduceIte, hsc_eq]
        rw [bv_eq_iff_nat (by cases old <;> simp <;> omega) (by cases yb <;> simp <;> omega)]
        cases old <;> cases yb <;> decide
      by_cases hold : old = yb
      · rw [if_pos hold]
        obtain ⟨t', ht'⟩ : ∃ t', t9 = t' + 2 := ⟨t9 - 2, by omega⟩
        let sR : State (verMachine.width z) := { s126 with pc := L_REDUCE }
        have hs127 : step verProg { s126 with pc := 127 } = .go sR := by
          rw [step_ifEq rfl rfl]; simp [heq_cmp, hold, sR]
        have hEval1 : EvalInv z L sR posX (posY + 1) stk nextNode nodeOf env := by
          refine ⟨hinv.lim_eq, hinv.endX_le, hinv.posX_ge, hinv.posX_le, by have := hinv.posY_ge; omega, by omega,
                  hinv.stk_le, hinv.next_le,
                  by simp [sR, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r0_eq],
                  by simp [sR, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r1_eq],
                  by simp [sR, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r2_eq],
                  by simp [sR, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r3_eq],
                  by simp [sR, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r4_eq],
                  by simp [sR, s126, s125, s124, s123, s122, s121, s120],
                  by simp [sR, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r6_eq],
                  by simp [sR, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r7_eq],
                  by simp [sR, s126, s125, s124, s123, s122, s121, s120, s119, hinv.r8_eq],
                  hinv.mem_bits, hinv.mem_stk, hinv.trie⟩
        refine ⟨sR, 11, by omega, ?_, rfl, rfl, hEval1⟩
        have hteq : t - 11 = t' := by omega
        rw [hpre, ht', run_step_go hs126, run_step_go hs127, hteq]
      · rw [if_neg hold]
        obtain ⟨t', ht'⟩ : ∃ t', t9 = t' + 3 := ⟨t9 - 3, by omega⟩
        have hs127 : step verProg { s126 with pc := 127 } = .go { s126 with pc := 128 } := by
          rw [step_ifEq rfl rfl]; simp [heq_cmp, hold]
        have hs128 : step verProg { s126 with pc := 128 } = .go { s126 with pc := L_REJECT } := step_jump rfl rfl
        rw [hpre, ht', run_step_go hs126, run_step_go hs127, run_step_go hs128]
        exact run_reject (by omega) rfl

/-- `L_REDUCE` (`131..166`): finish when stack is empty, or apply top operator on stack. -/
private lemma reduce_step_sim {z : Bits} {L posX posY nextNode t : Nat} {val : Bool}
    {s : State (verMachine.width z)} {stk : List Op}
    {nodeOf : Bits → Option Nat} {env : Bits → Option Bool}
    (hinv : EvalInv z L s posX posY stk nextNode nodeOf env)
    (hpc : s.pc = L_REDUCE)
    (hr9 : s.reg 9 = BitVec.ofNat (verMachine.width z) val.toNat)
    (ht : 16 ≤ t) :
    match stk with
    | [] =>
      ∃ out, run verProg t (fun _ => 0) s =
        some (((z.drop posX).take (2 * L + 1 - posX)).isEmpty && (z.drop posY).isEmpty && val, out)
    | .neg :: stk' =>
      ∃ (s' : State (verMachine.width z)) (d : Nat), d ≤ 15 ∧
        run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) s' ∧
        s'.pc = L_REDUCE ∧ s'.reg 9 = BitVec.ofNat (verMachine.width z) (!val).toNat ∧
        EvalInv z L s' posX posY stk' nextNode nodeOf env
    | .bothL :: stk' =>
      ∃ (s' : State (verMachine.width z)) (d : Nat), d ≤ 15 ∧
        run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) s' ∧
        s'.pc = L_PARSE ∧
        EvalInv z L s' posX posY (.bothR val :: stk') nextNode nodeOf env
    | .eitherL :: stk' =>
      ∃ (s' : State (verMachine.width z)) (d : Nat), d ≤ 15 ∧
        run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) s' ∧
        s'.pc = L_PARSE ∧
        EvalInv z L s' posX posY (.eitherR val :: stk') nextNode nodeOf env
    | .bothR a :: stk' =>
      ∃ (s' : State (verMachine.width z)) (d : Nat), d ≤ 15 ∧
        run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) s' ∧
        s'.pc = L_REDUCE ∧ s'.reg 9 = BitVec.ofNat (verMachine.width z) (a && val).toNat ∧
        EvalInv z L s' posX posY stk' nextNode nodeOf env
    | .eitherR a :: stk' =>
      ∃ (s' : State (verMachine.width z)) (d : Nat), d ≤ 15 ∧
        run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) s' ∧
        s'.pc = L_REDUCE ∧ s'.reg 9 = BitVec.ofNat (verMachine.width z) (a || val).toNat ∧
        EvalInv z L s' posX posY stk' nextNode nodeOf env := by
  have ⟨hw5, hlen_lt⟩ := ver_width_bounds z
  have hstk_bnd : stk.length ≤ z.length := by
    have := hinv.stk_le; have := hinv.posX_le; have := hinv.endX_le; omega
  cases stk with
  | nil =>
    obtain ⟨t1, ht1⟩ : ∃ t1, t = t1 + 1 := ⟨t - 1, by omega⟩
    have hs131 : step verProg s = .go { s with pc := L_FINISH } := by
      rw [step_ifEq hpc rfl, hinv.r6_eq, hinv.r0_eq]; simp
    rw [ht1, run_step_go hs131]
    have hx_empty : ((z.drop posX).take (2 * L + 1 - posX)).isEmpty = decide (posX = 2 * L + 1) := by
      by_cases hx : posX = 2 * L + 1
      · simp [hx]
      · have hlt : posX < 2 * L + 1 := by have := hinv.posX_le; omega
        rw [slice_eq_cons hlt hinv.endX_le]; simp [hx]
    have hy_empty : (z.drop posY).isEmpty = decide (posY = z.length) := by
      by_cases hy : posY = z.length
      · rw [hy, List.drop_length]; simp
      · have hlt : posY < z.length := by have := hinv.posY_le; omega
        rw [List.drop_eq_getElem_cons hlt, List.isEmpty_cons, decide_eq_false hy]
    rw [hx_empty, hy_empty]
    have hx_cmp : (s.reg 4 == s.reg 3) = decide (posX = 2 * L + 1) := by
      rw [hinv.r4_eq, hinv.r3_eq]; exact bv_eq_iff_nat (by have := hinv.posX_le; have := hinv.endX_le; omega) (by have := hinv.endX_le; omega)
    obtain ⟨t2, ht2⟩ : ∃ t2, t1 = t2 + 2 := ⟨t1 - 2, by omega⟩
    by_cases hx : posX = 2 * L + 1
    · have hs160 : step verProg { s with pc := L_FINISH } = .go { s with pc := 162 } := by
        rw [step_ifEq rfl rfl]; simp [hx_cmp, hx]
      have hy_cmp : (s.reg 5 == s.reg 0) = decide (posY = z.length) := by
        rw [hinv.r5_eq, hinv.r0_eq]; exact bv_eq_iff_nat (by have := hinv.posY_le; omega) (by omega)
      by_cases hy : posY = z.length
      · have hs162 : step verProg { s with pc := 162 } = .go { s with pc := 164 } := by
          rw [step_ifEq rfl rfl]; simp [hy_cmp, hy]
        have hv_cmp : (s.reg 9 == s.reg 2) = val := by
          rw [hr9, hinv.r2_eq, bv_eq_iff_nat (by cases val <;> simp <;> omega) (by omega)]
          cases val <;> decide
        obtain ⟨t3, ht3⟩ : ∃ t3, t2 = t3 + 2 := ⟨t2 - 2, by omega⟩
        cases hv : val
        · have hs164 : step verProg { s with pc := 164 } = .go { s with pc := 165 } := by
            rw [step_ifEq rfl rfl]; simp [hv_cmp, hv]
          have hs165 : step verProg { s with pc := 165 } = .halt false := rfl
          rw [ht2, run_step_go hs160, run_step_go hs162, ht3, run_step_go hs164, run_step_halt hs165]
          simp only [hx, hy, decide_true, Bool.true_and]; exact ⟨_, rfl⟩
        · have hs164 : step verProg { s with pc := 164 } = .go { s with pc := L_ACCEPT } := by
            rw [step_ifEq rfl rfl]; simp [hv_cmp, hv]
          have hs166 : step verProg { s with pc := L_ACCEPT } = .halt true := rfl
          rw [ht2, run_step_go hs160, run_step_go hs162, ht3, run_step_go hs164, run_step_halt hs166]
          simp only [hx, hy, decide_true, Bool.true_and]; exact ⟨_, rfl⟩
      · have hs162 : step verProg { s with pc := 162 } = .go { s with pc := 163 } := by
          rw [step_ifEq rfl rfl]; simp [hy_cmp, hy]
        obtain ⟨t3, ht3⟩ : ∃ t3, t2 = t3 + 1 := ⟨t2 - 1, by omega⟩
        have hs163 : step verProg { s with pc := 163 } = .halt false := rfl
        rw [ht2, run_step_go hs160, run_step_go hs162, ht3, run_step_halt hs163]
        simp only [hx, hy, decide_true, decide_false, Bool.true_and, Bool.false_and]; exact ⟨_, rfl⟩
    · have hs160 : step verProg { s with pc := L_FINISH } = .go { s with pc := 161 } := by
        rw [step_ifEq rfl rfl]; simp [hx_cmp, hx]
      have hs161 : step verProg { s with pc := 161 } = .halt false := rfl
      rw [ht2, run_step_go hs160, run_step_halt hs161]
      simp only [hx, decide_false, Bool.false_and]; exact ⟨_, rfl⟩
  | cons op stk' =>
    have hsp_ne : (s.reg 6 == s.reg 0) = false := by
      rw [hinv.r6_eq, hinv.r0_eq, bv_eq_iff_nat (by omega) (by omega)]
      simp
    have hs131 : step verProg s = .go { s with pc := 132 } := by
      rw [step_ifEq hpc rfl, hsp_ne]; rfl
    let s133 : State (verMachine.width z) :=
      { s with pc := 133, reg := fun j => if j = 6 then BitVec.ofNat (verMachine.width z) (z.length + stk'.length) else s.reg j }
    have hs132 : step verProg { s with pc := 132 } = .go s133 := by
      have hsub : s.reg 6 - s.reg 2 = BitVec.ofNat (verMachine.width z) (z.length + stk'.length) := by
        rw [hinv.r6_eq, hinv.r2_eq, bv_sub_ofNat (by simp; omega)]; simp
      rw [step_sub rfl rfl]; simp [s133, hsub]
    have hsp_toNat : (s133.reg 6).toNat = z.length + stk'.length := by
      change (BitVec.ofNat (verMachine.width z) (z.length + stk'.length)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp at hstk_bnd; omega)]
    have hmem_top : s133.mem (z.length + stk'.length) = BitVec.ofNat (verMachine.width z) op.code := by
      have hm := hinv.mem_stk stk'.length (by simp)
      have hidx : (op :: stk').length - 1 - stk'.length = 0 := by simp
      simpa [hidx] using hm
    let s134 : State (verMachine.width z) :=
      { s133 with pc := 134, reg := fun j => if j = 10 then BitVec.ofNat (verMachine.width z) op.code else s133.reg j }
    have hs133 : step verProg s133 = .go s134 := by
      rw [step_load (k := 133) (s := s133) rfl rfl hinv.lim_eq, hsp_toNat, hmem_top]
    have hpop_inv : ∀ (s' : State (verMachine.width z)),
        s'.limit = 0 → s'.mem = s.mem → (∀ j, j ≤ 8 → s'.reg j = s134.reg j) →
        EvalInv z L s' posX posY stk' nextNode nodeOf env := by
      intro s' hlim' hmem' hlow'
      refine ⟨hlim', hinv.endX_le, hinv.posX_ge, hinv.posX_le, hinv.posY_ge, hinv.posY_le,
              by have := hinv.stk_le; simp at this; omega, hinv.next_le,
              by rw [hlow' 0 (by omega)]; simp [s134, s133, hinv.r0_eq],
              by rw [hlow' 1 (by omega)]; simp [s134, s133, hinv.r1_eq],
              by rw [hlow' 2 (by omega)]; simp [s134, s133, hinv.r2_eq],
              by rw [hlow' 3 (by omega)]; simp [s134, s133, hinv.r3_eq],
              by rw [hlow' 4 (by omega)]; simp [s134, s133, hinv.r4_eq],
              by rw [hlow' 5 (by omega)]; simp [s134, s133, hinv.r5_eq],
              by rw [hlow' 6 (by omega)]; simp [s134, s133],
              by rw [hlow' 7 (by omega)]; simp [s134, s133, hinv.r7_eq],
              by rw [hlow' 8 (by omega)]; simp [s134, s133, hinv.r8_eq],
              by rw [hmem']; exact hinv.mem_bits,
              fun j hj => by
                rw [hmem']
                have hm := hinv.mem_stk j (by simp; omega)
                have hidx : (op :: stk').length - 1 - j = (stk'.length - 1 - j) + 1 := by simp; omega
                simp only [hidx, List.getElem_cons_succ] at hm; exact hm,
              by rw [hmem']; exact hinv.trie⟩
    have hrep_inv : ∀ (op' : Op) (s' : State (verMachine.width z)),
        s'.limit = 0 →
        s'.mem = (fun a => if a = z.length + stk'.length then BitVec.ofNat (verMachine.width z) op'.code else s.mem a) →
        (∀ j, j ≤ 8 → j ≠ 6 → s'.reg j = s134.reg j) →
        s'.reg 6 = BitVec.ofNat (verMachine.width z) (z.length + (op' :: stk').length) →
        EvalInv z L s' posX posY (op' :: stk') nextNode nodeOf env := by
      intro op' s' hlim' hmem' hlow' hr6'
      have hslot_lt : z.length + stk'.length < 4 * z.length + 4 := by simp at hstk_bnd; omega
      refine ⟨hlim', hinv.endX_le, hinv.posX_ge, hinv.posX_le, hinv.posY_ge, hinv.posY_le,
              by simpa using hinv.stk_le, hinv.next_le,
              by rw [hlow' 0 (by omega) (by omega)]; simp [s134, s133, hinv.r0_eq],
              by rw [hlow' 1 (by omega) (by omega)]; simp [s134, s133, hinv.r1_eq],
              by rw [hlow' 2 (by omega) (by omega)]; simp [s134, s133, hinv.r2_eq],
              by rw [hlow' 3 (by omega) (by omega)]; simp [s134, s133, hinv.r3_eq],
              by rw [hlow' 4 (by omega) (by omega)]; simp [s134, s133, hinv.r4_eq],
              by rw [hlow' 5 (by omega) (by omega)]; simp [s134, s133, hinv.r5_eq],
              hr6',
              by rw [hlow' 7 (by omega) (by omega)]; simp [s134, s133, hinv.r7_eq],
              by rw [hlow' 8 (by omega) (by omega)]; simp [s134, s133, hinv.r8_eq],
              fun i hi => by rw [hmem']; simp [show i ≠ z.length + stk'.length by omega, hinv.mem_bits i hi],
              fun j hj => by
                rw [hmem']
                by_cases hje : j = stk'.length
                · subst hje; simp
                · have hjlt : j < stk'.length := by simp at hj; omega
                  simp only [show z.length + j ≠ z.length + stk'.length by omega, ↓reduceIte]
                  have hm := hinv.mem_stk j (by simp; omega)
                  have hidx1 : (op :: stk').length - 1 - j = (stk'.length - 1 - j) + 1 := by simp; omega
                  have hidx2 : (op' :: stk').length - 1 - j = (stk'.length - 1 - j) + 1 := by simp; omega
                  simp only [hidx1, List.getElem_cons_succ] at hm; simp only [hidx2, List.getElem_cons_succ]; exact hm,
              ?_⟩
      have hT := hinv.trie
      refine ⟨hT.next_ge, hT.root_eq, hT.node_bounds, hT.node_inj, hT.prefix_closed, hT.env_dom, ?_, ?_, ?_⟩
      · intro bs u b hu
        have hu1 := (hT.node_bounds bs u hu).1
        rw [hmem']; simp [show 4 * z.length + 4 * u + b.toNat ≠ z.length + stk'.length by omega]
        exact hT.child_mem bs u b hu
      · intro bs u hu
        have hu1 := (hT.node_bounds bs u hu).1
        rw [hmem']; simp [show 4 * z.length + 4 * u + 2 ≠ z.length + stk'.length by omega]
        exact hT.val_mem bs u hu
      · intro u hu k hk
        have hu1 : 2 ≤ u := le_trans hT.next_ge hu
        rw [hmem']; simp [show 4 * z.length + 4 * u + k ≠ z.length + stk'.length by omega]
        exact hT.fresh_zero u hu k hk
    have hbv_ne : ∀ a b : Nat, a ≤ 6 → b ≤ 6 → a ≠ b →
        (BitVec.ofNat (verMachine.width z) a == BitVec.ofNat (verMachine.width z) b) = false := by
      intro a b ha hb hab
      rw [bv_eq_iff_nat (by omega) (by omega)]; simp [hab]
    cases op with
    | neg =>
      obtain ⟨t', ht'⟩ : ∃ t', t = t' + 6 := ⟨t - 6, by omega⟩
      have hs134 : step verProg s134 = .go { s134 with pc := 146 } := by
        rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r1_eq]
      let s147 : State (verMachine.width z) :=
        { s134 with pc := 147, reg := fun j => if j = 9 then BitVec.ofNat (verMachine.width z) (!val).toNat else s134.reg j }
      have hs146 : step verProg { s134 with pc := 146 } = .go s147 := by
        rw [step_sub rfl rfl]
        have hsub : 1 - val.toNat = (!val).toNat := by cases val <;> decide
        simp [s147, s134, s133, hinv.r2_eq, hr9, bv_sub_ofNat (by cases val <;> decide : val.toNat ≤ 1), hsub]
      let s' : State (verMachine.width z) := { s147 with pc := L_REDUCE }
      have hs147 : step verProg s147 = .go s' := step_jump rfl rfl
      refine ⟨s', 6, by omega, ?_, rfl, by simp [s', s147],
              hpop_inv s' hinv.lim_eq rfl (fun j hj => by simp [s', s147, show j ≠ 9 by omega])⟩
      rw [ht', Nat.add_sub_cancel, run_step_go hs131, run_step_go hs132, run_step_go hs133,
          run_step_go hs134, run_step_go hs146, run_step_go hs147]
    | bothL =>
      obtain ⟨t', ht'⟩ : ∃ t', t = t' + 10 := ⟨t - 10, by omega⟩
      have hs134 : step verProg s134 = .go { s134 with pc := 135 } := by
        rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r1_eq, hbv_ne 1 0 (by omega) (by omega) (by omega)]
      have hs135 : step verProg { s134 with pc := 135 } = .go { s134 with pc := 148 } := by
        rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r2_eq]
      let s149 : State (verMachine.width z) :=
        { s134 with pc := 149, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 3 else s134.reg j }
      have hs148 : step verProg { s134 with pc := 148 } = .go s149 := rfl
      let s150 : State (verMachine.width z) :=
        { s149 with pc := 150, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) (Op.bothR val).code else s149.reg j }
      have hs149 : step verProg s149 = .go s150 := by
        rw [step_add rfl rfl]
        have hc : 3 + val.toNat = (Op.bothR val).code := by cases val <;> decide
        simp [s150, s149, s134, s133, hr9, bv_add_ofNat, hc]
      let mem1 : Nat → BitVec (verMachine.width z) :=
        fun a => if a = z.length + stk'.length then BitVec.ofNat (verMachine.width z) (Op.bothR val).code else s.mem a
      let s151 : State (verMachine.width z) := { s150 with pc := 151, mem := mem1 }
      have hs150 : step verProg s150 = .go s151 := by
        have hsp' : (s150.reg 6).toNat = z.length + stk'.length := hsp_toNat
        rw [step_store (k := 150) (s := s150) rfl rfl hinv.lim_eq, hsp']
        simp [s151, mem1, s150, s149, s134, s133]
      let s152 : State (verMachine.width z) :=
        { s151 with pc := 152, reg := fun j => if j = 6 then BitVec.ofNat (verMachine.width z) (z.length + (Op.bothR val :: stk').length) else s151.reg j }
      have hs151 : step verProg s151 = .go s152 := by
        rw [step_add rfl rfl]
        have hlen : z.length + stk'.length + 1 = z.length + (Op.bothR val :: stk').length := by simp; omega
        simp [s152, s151, s150, s149, s134, s133, hinv.r2_eq, bv_add_ofNat, hlen]
      let s' : State (verMachine.width z) := { s152 with pc := L_PARSE }
      have hs152 : step verProg s152 = .go s' := step_jump rfl rfl
      refine ⟨s', 10, by omega, ?_, rfl,
              hrep_inv (.bothR val) s' hinv.lim_eq rfl
                (fun j hj hj6 => by simp [s', s152, s151, s150, s149, hj6, show j ≠ 11 by omega])
                (by simp [s', s152])⟩
      rw [ht', Nat.add_sub_cancel, run_step_go hs131, run_step_go hs132, run_step_go hs133,
          run_step_go hs134, run_step_go hs135, run_step_go hs148, run_step_go hs149,
          run_step_go hs150, run_step_go hs151, run_step_go hs152]
    | eitherL =>
      obtain ⟨t', ht'⟩ : ∃ t', t = t' + 12 := ⟨t - 12, by omega⟩
      have hs134 : step verProg s134 = .go { s134 with pc := 135 } := by
        rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r1_eq, hbv_ne 2 0 (by omega) (by omega) (by omega)]
      have hs135 : step verProg { s134 with pc := 135 } = .go { s134 with pc := 136 } := by
        rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r2_eq, hbv_ne 2 1 (by omega) (by omega) (by omega)]
      let s137 : State (verMachine.width z) :=
        { s134 with pc := 137, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 2 else s134.reg j }
      have hs136 : step verProg { s134 with pc := 136 } = .go s137 := rfl
      have hs137 : step verProg s137 = .go { s137 with pc := 153 } := by
        rw [step_ifEq rfl rfl]; simp [s137, s134, Op.code]
      let s154 : State (verMachine.width z) :=
        { s137 with pc := 154, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 5 else s137.reg j }
      have hs153 : step verProg { s137 with pc := 153 } = .go s154 := rfl
      let s155 : State (verMachine.width z) :=
        { s154 with pc := 155, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) (Op.eitherR val).code else s154.reg j }
      have hs154 : step verProg s154 = .go s155 := by
        rw [step_add rfl rfl]
        have hc : 5 + val.toNat = (Op.eitherR val).code := by cases val <;> decide
        simp [s155, s154, s137, s134, s133, hr9, bv_add_ofNat, hc]
      let mem1 : Nat → BitVec (verMachine.width z) :=
        fun a => if a = z.length + stk'.length then BitVec.ofNat (verMachine.width z) (Op.eitherR val).code else s.mem a
      let s156 : State (verMachine.width z) := { s155 with pc := 156, mem := mem1 }
      have hs155 : step verProg s155 = .go s156 := by
        have hsp' : (s155.reg 6).toNat = z.length + stk'.length := hsp_toNat
        rw [step_store (k := 155) (s := s155) rfl rfl hinv.lim_eq, hsp']
        simp [s156, mem1, s155, s154, s137, s134, s133]
      let s157 : State (verMachine.width z) :=
        { s156 with pc := 157, reg := fun j => if j = 6 then BitVec.ofNat (verMachine.width z) (z.length + (Op.eitherR val :: stk').length) else s156.reg j }
      have hs156 : step verProg s156 = .go s157 := by
        rw [step_add rfl rfl]
        have hlen : z.length + stk'.length + 1 = z.length + (Op.eitherR val :: stk').length := by simp; omega
        simp [s157, s156, s155, s154, s137, s134, s133, hinv.r2_eq, bv_add_ofNat, hlen]
      let s' : State (verMachine.width z) := { s157 with pc := L_PARSE }
      have hs157 : step verProg s157 = .go s' := step_jump rfl rfl
      refine ⟨s', 12, by omega, ?_, rfl,
              hrep_inv (.eitherR val) s' hinv.lim_eq rfl
                (fun j hj hj6 => by simp [s', s157, s156, s155, s154, s137, hj6, show j ≠ 11 by omega])
                (by simp [s', s157])⟩
      rw [ht', Nat.add_sub_cancel, run_step_go hs131, run_step_go hs132, run_step_go hs133,
          run_step_go hs134, run_step_go hs135, run_step_go hs136, run_step_go hs137,
          run_step_go hs153, run_step_go hs154, run_step_go hs155, run_step_go hs156, run_step_go hs157]
    | bothR a =>
      cases a with
      | false =>
        obtain ⟨t', ht'⟩ : ∃ t', t = t' + 11 := ⟨t - 11, by omega⟩
        have hs134 : step verProg s134 = .go { s134 with pc := 135 } := by
          rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r1_eq, hbv_ne 3 0 (by omega) (by omega) (by omega)]
        have hs135 : step verProg { s134 with pc := 135 } = .go { s134 with pc := 136 } := by
          rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r2_eq, hbv_ne 3 1 (by omega) (by omega) (by omega)]
        let s137 : State (verMachine.width z) :=
          { s134 with pc := 137, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 2 else s134.reg j }
        have hs136 : step verProg { s134 with pc := 136 } = .go s137 := rfl
        have hs137 : step verProg s137 = .go { s137 with pc := 138 } := by
          rw [step_ifEq rfl rfl]; simp [s137, s134, Op.code, hbv_ne 3 2 (by omega) (by omega) (by omega)]
        let s139 : State (verMachine.width z) :=
          { s137 with pc := 139, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 3 else s137.reg j }
        have hs138 : step verProg { s137 with pc := 138 } = .go s139 := rfl
        have hs139 : step verProg s139 = .go { s139 with pc := 158 } := by
          rw [step_ifEq rfl rfl]; simp [s139, s137, s134, Op.code]
        let s159 : State (verMachine.width z) :=
          { s139 with pc := 159, reg := fun j => if j = 9 then BitVec.ofNat (verMachine.width z) 0 else s139.reg j }
        have hs158 : step verProg { s139 with pc := 158 } = .go s159 := rfl
        let s' : State (verMachine.width z) := { s159 with pc := L_REDUCE }
        have hs159 : step verProg s159 = .go s' := step_jump rfl rfl
        refine ⟨s', 11, by omega, ?_, rfl, by simp [s', s159],
                hpop_inv s' hinv.lim_eq rfl (fun j hj => by simp [s', s159, s139, s137, show j ≠ 9 by omega, show j ≠ 11 by omega])⟩
        rw [ht', Nat.add_sub_cancel, run_step_go hs131, run_step_go hs132, run_step_go hs133,
            run_step_go hs134, run_step_go hs135, run_step_go hs136, run_step_go hs137,
            run_step_go hs138, run_step_go hs139, run_step_go hs158, run_step_go hs159]
      | true =>
        obtain ⟨t', ht'⟩ : ∃ t', t = t' + 11 := ⟨t - 11, by omega⟩
        have hs134 : step verProg s134 = .go { s134 with pc := 135 } := by
          rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r1_eq, hbv_ne 4 0 (by omega) (by omega) (by omega)]
        have hs135 : step verProg { s134 with pc := 135 } = .go { s134 with pc := 136 } := by
          rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r2_eq, hbv_ne 4 1 (by omega) (by omega) (by omega)]
        let s137 : State (verMachine.width z) :=
          { s134 with pc := 137, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 2 else s134.reg j }
        have hs136 : step verProg { s134 with pc := 136 } = .go s137 := rfl
        have hs137 : step verProg s137 = .go { s137 with pc := 138 } := by
          rw [step_ifEq rfl rfl]; simp [s137, s134, Op.code, hbv_ne 4 2 (by omega) (by omega) (by omega)]
        let s139 : State (verMachine.width z) :=
          { s137 with pc := 139, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 3 else s137.reg j }
        have hs138 : step verProg { s137 with pc := 138 } = .go s139 := rfl
        have hs139 : step verProg s139 = .go { s139 with pc := 140 } := by
          rw [step_ifEq rfl rfl]; simp [s139, s137, s134, Op.code, hbv_ne 4 3 (by omega) (by omega) (by omega)]
        let s141 : State (verMachine.width z) :=
          { s139 with pc := 141, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 4 else s139.reg j }
        have hs140 : step verProg { s139 with pc := 140 } = .go s141 := rfl
        let s' : State (verMachine.width z) := { s141 with pc := L_REDUCE }
        have hs141 : step verProg s141 = .go s' := by
          rw [step_ifEq rfl rfl]; simp [s', s141, s139, s137, s134, Op.code]
        refine ⟨s', 11, by omega, ?_, rfl, by simp [s', s141, s139, s137, s134, s133, hr9],
                hpop_inv s' hinv.lim_eq rfl (fun j hj => by simp [s', s141, s139, s137, show j ≠ 11 by omega])⟩
        rw [ht', Nat.add_sub_cancel, run_step_go hs131, run_step_go hs132, run_step_go hs133,
            run_step_go hs134, run_step_go hs135, run_step_go hs136, run_step_go hs137,
            run_step_go hs138, run_step_go hs139, run_step_go hs140, run_step_go hs141]
    | eitherR a =>
      cases a with
      | false =>
        obtain ⟨t', ht'⟩ : ∃ t', t = t' + 13 := ⟨t - 13, by omega⟩
        have hs134 : step verProg s134 = .go { s134 with pc := 135 } := by
          rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r1_eq, hbv_ne 5 0 (by omega) (by omega) (by omega)]
        have hs135 : step verProg { s134 with pc := 135 } = .go { s134 with pc := 136 } := by
          rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r2_eq, hbv_ne 5 1 (by omega) (by omega) (by omega)]
        let s137 : State (verMachine.width z) :=
          { s134 with pc := 137, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 2 else s134.reg j }
        have hs136 : step verProg { s134 with pc := 136 } = .go s137 := rfl
        have hs137 : step verProg s137 = .go { s137 with pc := 138 } := by
          rw [step_ifEq rfl rfl]; simp [s137, s134, Op.code, hbv_ne 5 2 (by omega) (by omega) (by omega)]
        let s139 : State (verMachine.width z) :=
          { s137 with pc := 139, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 3 else s137.reg j }
        have hs138 : step verProg { s137 with pc := 138 } = .go s139 := rfl
        have hs139 : step verProg s139 = .go { s139 with pc := 140 } := by
          rw [step_ifEq rfl rfl]; simp [s139, s137, s134, Op.code, hbv_ne 5 3 (by omega) (by omega) (by omega)]
        let s141 : State (verMachine.width z) :=
          { s139 with pc := 141, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 4 else s139.reg j }
        have hs140 : step verProg { s139 with pc := 140 } = .go s141 := rfl
        have hs141 : step verProg s141 = .go { s141 with pc := 142 } := by
          rw [step_ifEq rfl rfl]; simp [s141, s139, s137, s134, Op.code, hbv_ne 5 4 (by omega) (by omega) (by omega)]
        let s143 : State (verMachine.width z) :=
          { s141 with pc := 143, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 5 else s141.reg j }
        have hs142 : step verProg { s141 with pc := 142 } = .go s143 := rfl
        let s' : State (verMachine.width z) := { s143 with pc := L_REDUCE }
        have hs143 : step verProg s143 = .go s' := by
          rw [step_ifEq rfl rfl]; simp [s', s143, s141, s139, s137, s134, Op.code]
        refine ⟨s', 13, by omega, ?_, rfl, by simp [s', s143, s141, s139, s137, s134, s133, hr9],
                hpop_inv s' hinv.lim_eq rfl (fun j hj => by simp [s', s143, s141, s139, s137, show j ≠ 11 by omega])⟩
        rw [ht', Nat.add_sub_cancel, run_step_go hs131, run_step_go hs132, run_step_go hs133,
            run_step_go hs134, run_step_go hs135, run_step_go hs136, run_step_go hs137,
            run_step_go hs138, run_step_go hs139, run_step_go hs140, run_step_go hs141,
            run_step_go hs142, run_step_go hs143]
      | true =>
        obtain ⟨t', ht'⟩ : ∃ t', t = t' + 15 := ⟨t - 15, by omega⟩
        have hs134 : step verProg s134 = .go { s134 with pc := 135 } := by
          rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r1_eq, hbv_ne 6 0 (by omega) (by omega) (by omega)]
        have hs135 : step verProg { s134 with pc := 135 } = .go { s134 with pc := 136 } := by
          rw [step_ifEq rfl rfl]; simp [s134, s133, Op.code, hinv.r2_eq, hbv_ne 6 1 (by omega) (by omega) (by omega)]
        let s137 : State (verMachine.width z) :=
          { s134 with pc := 137, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 2 else s134.reg j }
        have hs136 : step verProg { s134 with pc := 136 } = .go s137 := rfl
        have hs137 : step verProg s137 = .go { s137 with pc := 138 } := by
          rw [step_ifEq rfl rfl]; simp [s137, s134, Op.code, hbv_ne 6 2 (by omega) (by omega) (by omega)]
        let s139 : State (verMachine.width z) :=
          { s137 with pc := 139, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 3 else s137.reg j }
        have hs138 : step verProg { s137 with pc := 138 } = .go s139 := rfl
        have hs139 : step verProg s139 = .go { s139 with pc := 140 } := by
          rw [step_ifEq rfl rfl]; simp [s139, s137, s134, Op.code, hbv_ne 6 3 (by omega) (by omega) (by omega)]
        let s141 : State (verMachine.width z) :=
          { s139 with pc := 141, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 4 else s139.reg j }
        have hs140 : step verProg { s139 with pc := 140 } = .go s141 := rfl
        have hs141 : step verProg s141 = .go { s141 with pc := 142 } := by
          rw [step_ifEq rfl rfl]; simp [s141, s139, s137, s134, Op.code, hbv_ne 6 4 (by omega) (by omega) (by omega)]
        let s143 : State (verMachine.width z) :=
          { s141 with pc := 143, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 5 else s141.reg j }
        have hs142 : step verProg { s141 with pc := 142 } = .go s143 := rfl
        have hs143 : step verProg s143 = .go { s143 with pc := 144 } := by
          rw [step_ifEq rfl rfl]; simp [s143, s141, s139, s137, s134, Op.code, hbv_ne 6 5 (by omega) (by omega) (by omega)]
        let s145 : State (verMachine.width z) :=
          { s143 with pc := 145, reg := fun j => if j = 9 then BitVec.ofNat (verMachine.width z) 1 else s143.reg j }
        have hs144 : step verProg { s143 with pc := 144 } = .go s145 := rfl
        let s' : State (verMachine.width z) := { s145 with pc := L_REDUCE }
        have hs145 : step verProg s145 = .go s' := step_jump rfl rfl
        refine ⟨s', 15, by omega, ?_, rfl, by simp [s', s145],
                hpop_inv s' hinv.lim_eq rfl (fun j hj => by simp [s', s145, s143, s141, s139, s137, show j ≠ 9 by omega, show j ≠ 11 by omega])⟩
        rw [ht', Nat.add_sub_cancel, run_step_go hs131, run_step_go hs132, run_step_go hs133,
            run_step_go hs134, run_step_go hs135, run_step_go hs136, run_step_go hs137,
            run_step_go hs138, run_step_go hs139, run_step_go hs140, run_step_go hs141,
            run_step_go hs142, run_step_go hs143, run_step_go hs144, run_step_go hs145]

/-- Push `op` (`reg 10 = op.code`) at `k: store 6 10; k+1: add 6 6 2; k+2: jump L_PARSE`. -/
private lemma pushOp_sim {z : Bits} {L posX posY k nextNode t : Nat} {op : Op}
    {s : State (verMachine.width z)} {stk : List Op}
    {nodeOf : Bits → Option Nat} {env : Bits → Option Bool}
    (hinv : EvalInv z L s posX posY stk nextNode nodeOf env)
    (hstk_room : stk.length + 1 ≤ posX - (L + 1))
    (hpc : s.pc = k) (hr10 : s.reg 10 = BitVec.ofNat (verMachine.width z) op.code)
    (hi0 : verProg[k]? = some (.store 6 10))
    (hi1 : verProg[k + 1]? = some (.binary .add 6 6 2))
    (hi2 : verProg[k + 2]? = some (.jump L_PARSE))
    (ht : 3 ≤ t) :
    ∃ s' : State (verMachine.width z),
      run verProg t (fun _ => 0) s = run verProg (t - 3) (fun _ => 0) s' ∧
      s'.pc = L_PARSE ∧
      EvalInv z L s' posX posY (op :: stk) nextNode nodeOf env := by
  have ⟨hw5, hlen_lt⟩ := ver_width_bounds z
  have hstk_bnd : stk.length ≤ z.length := by
    have := hinv.stk_le; have := hinv.posX_le; have := hinv.endX_le; omega
  have hsp_toNat : (s.reg 6).toNat = z.length + stk.length := by
    rw [hinv.r6_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 3 := ⟨t - 3, by omega⟩
  let mem1 : Nat → BitVec (verMachine.width z) :=
    fun a => if a = z.length + stk.length then BitVec.ofNat (verMachine.width z) op.code else s.mem a
  let s1 : State (verMachine.width z) := { s with pc := k + 1, mem := mem1 }
  have h1 : step verProg s = .go s1 := by
    rw [step_store hpc hi0 hinv.lim_eq]; simp [s1, mem1, hsp_toNat, hr10]
  let s2 : State (verMachine.width z) :=
    { s1 with pc := k + 2, reg := fun j => if j = 6 then BitVec.ofNat (verMachine.width z) (z.length + (op :: stk).length) else s1.reg j }
  have h2 : step verProg s1 = .go s2 := by
    rw [step_add rfl hi1]
    have hlen : z.length + stk.length + 1 = z.length + (op :: stk).length := by simp; omega
    simp [s2, s1, hinv.r6_eq, hinv.r2_eq, bv_add_ofNat, hlen]
  let s' : State (verMachine.width z) := { s2 with pc := L_PARSE }
  have h3 : step verProg s2 = .go s' := step_jump rfl hi2
  have hEval' : EvalInv z L s' posX posY (op :: stk) nextNode nodeOf env := by
    refine ⟨hinv.lim_eq, hinv.endX_le, hinv.posX_ge, hinv.posX_le, hinv.posY_ge, hinv.posY_le,
            by simpa using hstk_room, hinv.next_le,
            by simp [s', s2, s1, hinv.r0_eq], by simp [s', s2, s1, hinv.r1_eq],
            by simp [s', s2, s1, hinv.r2_eq], by simp [s', s2, s1, hinv.r3_eq],
            by simp [s', s2, s1, hinv.r4_eq], by simp [s', s2, s1, hinv.r5_eq],
            by simp [s', s2], by simp [s', s2, s1, hinv.r7_eq], by simp [s', s2, s1, hinv.r8_eq],
            fun i hi => by change mem1 i = _; simp [mem1, show i ≠ z.length + stk.length by omega, hinv.mem_bits i hi],
            fun j hj => by
              change mem1 (z.length + j) = _
              by_cases hje : j = stk.length
              · subst hje; simp [mem1]
              · have hjlt : j < stk.length := by simp at hj; omega
                simp only [mem1, show z.length + j ≠ z.length + stk.length by omega, ↓reduceIte]
                have hm := hinv.mem_stk j hjlt
                have hidx : (op :: stk).length - 1 - j = (stk.length - 1 - j) + 1 := by simp; omega
                simp only [hidx, List.getElem_cons_succ]; exact hm,
            ?_⟩
    have hT := hinv.trie
    refine ⟨hT.next_ge, hT.root_eq, hT.node_bounds, hT.node_inj, hT.prefix_closed, hT.env_dom, ?_, ?_, ?_⟩
    · intro bs u b hu
      have hu1 := (hT.node_bounds bs u hu).1
      change mem1 (4 * z.length + 4 * u + b.toNat) = _
      simp [mem1, show 4 * z.length + 4 * u + b.toNat ≠ z.length + stk.length by omega]
      exact hT.child_mem bs u b hu
    · intro bs u hu
      have hu1 := (hT.node_bounds bs u hu).1
      change mem1 (4 * z.length + 4 * u + 2) = _
      simp [mem1, show 4 * z.length + 4 * u + 2 ≠ z.length + stk.length by omega]
      exact hT.val_mem bs u hu
    · intro u hu k' hk'
      have hu1 : 2 ≤ u := le_trans hT.next_ge hu
      change mem1 (4 * z.length + 4 * u + k') = _
      simp [mem1, show 4 * z.length + 4 * u + k' ≠ z.length + stk.length by omega]
      exact hT.fresh_zero u hu k' hk'
  refine ⟨s', ?_, rfl, hEval'⟩
  rw [Nat.add_sub_cancel, run_step_go h1, run_step_go h2, run_step_go h3]

/-- `L_VAR` (`88..130`): parse `codeNat i` from `xRest`, walk trie, check witness bit, jump to `L_REDUCE`. -/
private lemma var_parse_sim {z : Bits} {L posX posY nextNode t : Nat}
    {s : State (verMachine.width z)} {stk : List Op}
    {nodeOf : Bits → Option Nat} {env : Bits → Option Bool}
    (hinv : EvalInv z L s posX posY stk nextNode nodeOf env)
    (hpc : s.pc = L_VAR)
    (ht : 25 * (2 * L + 1 - posX) + 30 ≤ t) :
    match parseCodeNat ((z.drop posX).take (2 * L + 1 - posX)) with
    | none => ∃ out, run verProg t (fun _ => 0) s = some (false, out)
    | some (bs, _) =>
      match z.drop posY with
      | [] => ∃ out, run verProg t (fun _ => 0) s = some (false, out)
      | yb :: _ =>
        match env bs with
        | none =>
          ∃ (sR : State (verMachine.width z)) (d nextNode' : Nat) (nodeOf' : Bits → Option Nat),
            d ≤ 22 * bs.length + 25 ∧
            run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) sR ∧
            sR.pc = L_REDUCE ∧
            sR.reg 9 = BitVec.ofNat (verMachine.width z) yb.toNat ∧
            posX + (2 * bs.length + 1) ≤ 2 * L + 1 ∧
            EvalInv z L sR (posX + (2 * bs.length + 1)) (posY + 1) stk nextNode' nodeOf' (Function.update env bs (some yb))
        | some old =>
          if old = yb then
            ∃ (sR : State (verMachine.width z)) (d nextNode' : Nat) (nodeOf' : Bits → Option Nat),
              d ≤ 22 * bs.length + 25 ∧
              run verProg t (fun _ => 0) s = run verProg (t - d) (fun _ => 0) sR ∧
              sR.pc = L_REDUCE ∧
              sR.reg 9 = BitVec.ofNat (verMachine.width z) yb.toNat ∧
              posX + (2 * bs.length + 1) ≤ 2 * L + 1 ∧
              EvalInv z L sR (posX + (2 * bs.length + 1)) (posY + 1) stk nextNode' nodeOf' env
          else
            ∃ out, run verProg t (fun _ => 0) s = some (false, out) := by
  have ⟨hw5, hlen_lt⟩ := ver_width_bounds z
  have hrem_z : 2 * L + 1 - posX ≤ z.length := by have := hinv.endX_le; omega
  obtain ⟨t1, ht1⟩ : ∃ t1, t = t1 + 1 := ⟨t - 1, by omega⟩
  let s89 : State (verMachine.width z) :=
    { s with pc := L_VAR_ONES, reg := fun j => if j = 11 then BitVec.ofNat (verMachine.width z) 0 else s.reg j }
  have hs88 : step verProg s = .go s89 := by rw [step_lit hpc rfl]
  have hinv89 : EvalInv z L s89 posX posY stk nextNode nodeOf env :=
    evalInv_bump_posX hinv (le_refl _) hinv.posX_le hinv.lim_eq rfl
      (fun j hj _ => by simp [s89, show j ≠ 11 by omega]) (by simp [s89, hinv.r4_eq])
  have hones := var_ones_sim z L (2 * L + 1 - posX) posX posY 0 s89 stk nextNode nodeOf env t1
    rfl hinv89 rfl (by simp [s89]) (by omega) (by omega)
  unfold parseCodeNat
  have hto_spec := takeOnes_spec ((z.drop posX).take (2 * L + 1 - posX))
  rcases hto : takeOnes ((z.drop posX).take (2 * L + 1 - posX)) with ⟨k, tl⟩
  rw [hto] at hones hto_spec
  rw [ht1, run_step_go hs88]
  rcases tl with _ | ⟨b0, rest⟩
  · exact hones
  · cases b0
    · simp only at hones ⊢
      obtain ⟨s95, d1, hd1, hrun95, hpc95, hr11_95, hle95, hinv95⟩ := hones
      simp only [Nat.zero_add] at hr11_95
      have hk_le_z : k ≤ z.length := by have := hinv.endX_le; omega
      have hrest_eq : rest = (z.drop (posX + k + 1)).take (2 * L + 1 - (posX + k + 1)) := by
        have hdrop_len : ((z.drop posX).take (2 * L + 1 - posX)).length = 2 * L + 1 - posX := by
          rw [List.length_take, List.length_drop]; have := hinv.endX_le; omega
        have hdrop1 : ((z.drop posX).take (2 * L + 1 - posX)).drop (k + 1) = rest := by
          rw [hto_spec.1, show List.replicate k true ++ false :: rest = (List.replicate k true ++ [false]) ++ rest by simp]
          exact List.drop_left' (by simp)
        rw [← hdrop1, List.drop_take, List.drop_drop]
        have hadd : posX + (k + 1) = posX + k + 1 := by omega
        have hsub : 2 * L + 1 - posX - (k + 1) = 2 * L + 1 - (posX + k + 1) := by omega
        rw [hadd, hsub]
      have hrest_len : rest.length = 2 * L + 1 - (posX + k + 1) := by
        rw [hrest_eq, List.length_take, List.length_drop]; have := hinv.endX_le; omega
      rw [hrun95]
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_neg (by omega)]
        obtain ⟨t', ht'⟩ : ∃ t', t1 - d1 = t' + 1 := ⟨t1 - d1 - 1, by omega⟩
        have hs95 : step verProg s95 = .go { s95 with pc := L_REJECT } := by
          rw [step_ifEq hpc95 rfl, hr11_95, hinv95.r1_eq]; simp
        rw [ht', run_step_go hs95]; exact run_reject (by omega) rfl
      · have hk_ne0 : (s95.reg 11 == s95.reg 1) = false := by
          rw [hr11_95, hinv95.r1_eq, bv_eq_iff_nat (by omega) (by omega)]; simp [hk0]
        have hs95 : step verProg s95 = .go { s95 with pc := 96 } := by
          rw [step_ifEq hpc95 rfl, hk_ne0]; rfl
        have hk_eq1 : (s95.reg 11 == s95.reg 2) = decide (k = 1) := by
          rw [hr11_95, hinv95.r2_eq]; exact bv_eq_iff_nat (by omega) (by omega)
        -- Advance from PC 96 to PC 100 (or reject if k ≥ 2 and head bit is missing/false)!
        have hcan_step :
            if 1 ≤ k ∧ k ≤ rest.length ∧ (k = 1 ∨ (rest.take k).head? = some true) then
              ∃ (s100 : State (verMachine.width z)) (dc : Nat), dc ≤ 5 ∧
                run verProg (t1 - d1) (fun _ => 0) s95 = run verProg (t1 - d1 - dc) (fun _ => 0) s100 ∧
                s100.pc = 100 ∧ s100.reg 11 = BitVec.ofNat (verMachine.width z) k ∧
                EvalInv z L s100 (posX + k + 1) posY stk nextNode nodeOf env
            else
              ∃ out, run verProg (t1 - d1) (fun _ => 0) s95 = some (false, out) := by
          by_cases hk1 : k = 1
          · have hs96 : step verProg { s95 with pc := 96 } = .go { s95 with pc := 100 } := by
              rw [step_ifEq rfl rfl]; simp [hk_eq1, hk1]
            by_cases hfit : 1 ≤ rest.length
            · rw [if_pos ⟨by omega, by omega, Or.inl hk1⟩]
              refine ⟨{ s95 with pc := 100 }, 2, by omega, ?_, rfl, hr11_95, evalInv_pc hinv95 100⟩
              have ht' : t1 - d1 = (t1 - d1 - 2) + 2 := by omega
              rw [ht', Nat.add_sub_cancel, run_step_go hs95, run_step_go hs96]
            · rw [if_neg (by omega)]
              -- k = 1 and rest = [], so posX + 2 = 2*L+1: trie_walk_sim will reject!
              have heof : posX + k + 1 = 2 * L + 1 := by omega
              obtain ⟨t', ht'⟩ : ∃ t', t1 - d1 = t' + 4 := ⟨t1 - d1 - 4, by omega⟩
              let s101 : State (verMachine.width z) :=
                { s95 with pc := L_TRIE_LOOP, reg := fun j => if j = 12 then BitVec.ofNat (verMachine.width z) 1 else s95.reg j }
              have hs100 : step verProg { s95 with pc := 100 } = .go s101 := rfl
              have hs101 : step verProg s101 = .go { s101 with pc := 102 } := by
                rw [step_ifEq rfl rfl]; simp [s101, hk_ne0]
              rw [ht', run_step_go hs95, run_step_go hs96, run_step_go hs100, run_step_go hs101]
              exact readBitX_eof
                (evalInv_bump_posX hinv95 (le_refl _) hinv95.posX_le hinv95.lim_eq rfl
                  (fun j hj _ => by simp [s101, show j ≠ 12 by omega]) (by simp [s101, hinv95.r4_eq]))
                heof rfl rfl (by omega)
          · have hs96 : step verProg { s95 with pc := 96 } = .go { s95 with pc := 97 } := by
              rw [step_ifEq rfl rfl]; simp [hk_eq1, hk1]
            by_cases heof : posX + k + 1 = 2 * L + 1
            · have hrl0 : rest.length = 0 := by omega
              rw [if_neg (by omega)]
              obtain ⟨t', ht'⟩ : ∃ t', t1 - d1 = t' + 2 := ⟨t1 - d1 - 2, by omega⟩
              rw [ht', run_step_go hs95, run_step_go hs96]
              exact readBitX_eof (evalInv_pc hinv95 97) heof rfl rfl (by omega)
            · have hlt_x : posX + k + 1 < 2 * L + 1 := by omega
              have hz_lt : posX + k + 1 < z.length := by have := hinv95.endX_le; omega
              have hne_eof : (s95.reg 4 == s95.reg 3) = false := by
                have := hinv95.endX_le
                rw [hinv95.r4_eq, hinv95.r3_eq, bv_eq_iff_nat (by omega) (by omega)]
                exact decide_eq_false (Nat.ne_of_lt hlt_x)
              have hs97 : step verProg { s95 with pc := 97 } = .go { s95 with pc := 98 } := by
                rw [step_ifEq rfl rfl]; simp [hne_eof]
              have hp_toNat : (s95.reg 4).toNat = posX + k + 1 := by
                rw [hinv95.r4_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              let s99 : State (verMachine.width z) :=
                { s95 with pc := 99, reg := fun j => if j = 10 then BitVec.ofNat (verMachine.width z) (z[posX + k + 1]'hz_lt).toNat else s95.reg j }
              have hs98 : step verProg { s95 with pc := 98 } = .go s99 := by
                rw [step_load (s := { s95 with pc := 98 }) rfl rfl hinv95.lim_eq]; simp [s99, hp_toNat, hinv95.mem_bits (posX + k + 1) hz_lt]
              have hrest_cons : rest = z[posX + k + 1]'hz_lt :: (z.drop (posX + k + 2)).take (2 * L + 1 - (posX + k + 2)) := by
                rw [hrest_eq]; exact slice_eq_cons hlt_x hinv95.endX_le
              have htake_hd : (rest.take k).head? = some (z[posX + k + 1]'hz_lt) := by
                obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
                rw [hrest_cons, List.take_succ_cons, List.head?_cons]
              cases hb : z[posX + k + 1]'hz_lt
              · rw [htake_hd, hb]
                rw [if_neg (by simp [hk1])]
                obtain ⟨t', ht'⟩ : ∃ t', t1 - d1 = t' + 5 := ⟨t1 - d1 - 5, by omega⟩
                have hs99 : step verProg s99 = .go { s99 with pc := L_REJECT } := by
                  rw [step_ifEq rfl rfl]; simp [s99, hb, hinv95.r1_eq]
                rw [ht', run_step_go hs95, run_step_go hs96, run_step_go hs97, run_step_go hs98, run_step_go hs99]
                exact run_reject (by omega) rfl
              · have hne0 : (s99.reg 10 == s99.reg 1) = false := by
                  simp only [s99, show (1 : Nat) ≠ 10 by decide, ↓reduceIte, hb, Bool.toNat_true, hinv95.r1_eq]
                  rw [bv_eq_iff_nat (by omega) (by omega)]; decide
                have hs99 : step verProg s99 = .go { s99 with pc := 100 } := by
                  rw [step_ifEq rfl rfl, hne0]; rfl
                have hinv100 : EvalInv z L { s99 with pc := 100 } (posX + k + 1) posY stk nextNode nodeOf env :=
                  evalInv_bump_posX hinv95 (le_refl _) hinv95.posX_le hinv95.lim_eq rfl
                    (fun j hj _ => by simp [s99, show j ≠ 10 by omega]) (by simp [s99, hinv95.r4_eq])
                by_cases hfit : k ≤ rest.length
                · rw [if_pos ⟨by omega, hfit, Or.inr (by rw [htake_hd, hb])⟩]
                  refine ⟨{ s99 with pc := 100 }, 5, by omega, ?_, rfl, by simp [s99, hr11_95], hinv100⟩
                  have ht' : t1 - d1 = (t1 - d1 - 5) + 5 := by omega
                  rw [ht', Nat.add_sub_cancel, run_step_go hs95, run_step_go hs96, run_step_go hs97,
                      run_step_go hs98, run_step_go hs99]
                · rw [if_neg (by omega)]
                  -- k > rest.length: trie_walk_sim rejects!
                  obtain ⟨t', ht'⟩ : ∃ t', t1 - d1 = t' + 6 := ⟨t1 - d1 - 6, by omega⟩
                  let s101 : State (verMachine.width z) :=
                    { s99 with pc := L_TRIE_LOOP, reg := fun j => if j = 12 then BitVec.ofNat (verMachine.width z) 1 else s99.reg j }
                  have hs100 : step verProg { s99 with pc := 100 } = .go s101 := rfl
                  have hinv101 : EvalInv z L s101 (posX + k + 1) posY stk nextNode nodeOf env :=
                    evalInv_bump_posX hinv100 (le_refl _) hinv100.posX_le hinv100.lim_eq rfl
                      (fun j hj _ => by simp [s101, show j ≠ 12 by omega]) (by simp [s101, s99, hinv95.r4_eq])
                  have hmin : min k (2 * L + 1 - (posX + k + 1)) = 2 * L + 1 - (posX + k + 1) := Nat.min_eq_right (by omega)
                  have hwalk := trie_walk_sim z L k (posX + k + 1) posY 1 [] s101 stk nextNode nodeOf env t'
                    hinv101 rfl (by simp [s101, s99, hr11_95]) (by simp [s101]) hinv101.trie.root_eq hk_le_z (by rw [hmin]; omega)
                  rw [if_neg (by omega)] at hwalk
                  rw [ht', run_step_go hs95, run_step_go hs96, run_step_go hs97, run_step_go hs98,
                      run_step_go hs99, run_step_go hs100]
                  exact hwalk
        by_cases hcond : 1 ≤ k ∧ k ≤ rest.length ∧ (k = 1 ∨ (rest.take k).head? = some true)
        · rw [if_pos hcond] at hcan_step
          rw [if_pos ⟨hcond.1, hcond.2.1⟩, if_pos hcond.2.2]
          obtain ⟨s100, dc, hdc, hrun100, hpc100, hr11_100, hinv100⟩ := hcan_step
          let s101 : State (verMachine.width z) :=
            { s100 with pc := L_TRIE_LOOP, reg := fun j => if j = 12 then BitVec.ofNat (verMachine.width z) 1 else s100.reg j }
          have hs100 : step verProg s100 = .go s101 := by rw [step_lit hpc100 rfl]
          have hinv101 : EvalInv z L s101 (posX + k + 1) posY stk nextNode nodeOf env :=
            evalInv_bump_posX hinv100 (le_refl _) hinv100.posX_le hinv100.lim_eq rfl
              (fun j hj _ => by simp [s101, show j ≠ 12 by omega]) (by simp [s101, hinv100.r4_eq])
          have hmin : min k (2 * L + 1 - (posX + k + 1)) = k := Nat.min_eq_left (by omega)
          have hwalk := trie_walk_sim z L k (posX + k + 1) posY 1 [] s101 stk nextNode nodeOf env (t1 - d1 - dc - 1)
            hinv101 rfl (by simp [s101, hr11_100]) (by simp [s101]) hinv101.trie.root_eq hk_le_z (by rw [hmin]; omega)
          rw [if_pos (by omega)] at hwalk
          obtain ⟨sL, dw, nextNode', cur', nodeOf', hdw, hrunL, hpcL, hr12L, hnode', hinvL⟩ := hwalk
          have hbs_eq : rest.take k = (z.drop (posX + k + 1)).take k := by
            rw [hrest_eq, List.take_take, Nat.min_eq_left (by omega)]
          have hbs_len : (rest.take k).length = k := List.length_take_of_le hcond.2.1
          rw [List.nil_append, ← hbs_eq] at hnode'
          have hleaf := var_leaf_sim hinvL hpcL hr12L hnode' (t := t1 - d1 - dc - 1 - dw) (by omega)
          have hpreL : run verProg (t1 - d1) (fun _ => 0) s95 = run verProg (t1 - d1 - dc - 1 - dw) (fun _ => 0) sL := by
            rw [hrun100]
            have h1 : t1 - d1 - dc = (t1 - d1 - dc - 1) + 1 := by omega
            rw [h1, run_step_go hs100, hrunL, Nat.add_sub_cancel]
          rw [hpreL]
          dsimp only
          cases hy : z.drop posY with
          | nil => rw [hy] at hleaf; exact hleaf
          | cons yb ys' =>
            rw [hy] at hleaf; dsimp only at hleaf ⊢
            cases he : env (rest.take k) with
            | none =>
              rw [he] at hleaf; dsimp only at hleaf ⊢
              obtain ⟨sR, dl, hdl, hrunR, hpcR, hr9R, hinvR⟩ := hleaf
              refine ⟨sR, 1 + d1 + dc + 1 + dw + dl, nextNode', nodeOf', by omega, ?_, hpcR, hr9R, by omega,
                      by simpa [hbs_len, show posX + k + 1 + k = posX + (2 * k + 1) by omega] using hinvR⟩
              have hteq : t1 + 1 - (1 + d1 + dc + 1 + dw + dl) = t1 - d1 - dc - 1 - dw - dl := by omega
              rw [hrunR, hteq]
            | some old =>
              rw [he] at hleaf; dsimp only at hleaf ⊢
              by_cases hold : old = yb
              · rw [if_pos hold] at hleaf ⊢
                obtain ⟨sR, dl, hdl, hrunR, hpcR, hr9R, hinvR⟩ := hleaf
                refine ⟨sR, 1 + d1 + dc + 1 + dw + dl, nextNode', nodeOf', by omega, ?_, hpcR, hr9R, by omega,
                        by simpa [hbs_len, show posX + k + 1 + k = posX + (2 * k + 1) by omega] using hinvR⟩
                have hteq : t1 + 1 - (1 + d1 + dc + 1 + dw + dl) = t1 - d1 - dc - 1 - dw - dl := by omega
                rw [hrunR, hteq]
              · rw [if_neg hold] at hleaf ⊢; exact hleaf
        · rw [if_neg hcond] at hcan_step
          by_cases h1 : 1 ≤ k ∧ k ≤ rest.length
          · rw [if_pos h1, if_neg (by intro h2; exact hcond ⟨h1.1, h1.2, h2⟩)]
            exact hcan_step
          · rw [if_neg h1]; exact hcan_step
    · exact hones

/-- `L_TAG111` (`68..87`): parses the remaining 4 bits `0, 1, 0, 0` of `codeNat 4` (`either`) and pushes `.eitherL`. -/
private lemma parse_either_sim {z : Bits} {L posX posY nextNode t : Nat}
    {s : State (verMachine.width z)} {stk : List Op}
    {nodeOf : Bits → Option Nat} {env : Bits → Option Bool}
    (hinv : EvalInv z L s posX posY stk nextNode nodeOf env)
    (hstk_room : stk.length + 1 ≤ posX + 4 - (L + 1))
    (hpc : s.pc = L_TAG111)
    (ht : 25 ≤ t) :
    match (z.drop posX).take (2 * L + 1 - posX) with
    | false :: true :: false :: false :: _ =>
      ∃ sP : State (verMachine.width z),
        run verProg t (fun _ => 0) s = run verProg (t - 20) (fun _ => 0) sP ∧
        sP.pc = L_PARSE ∧
        posX + 4 ≤ 2 * L + 1 ∧
        EvalInv z L sP (posX + 4) posY (.eitherL :: stk) nextNode nodeOf env
    | _ => ∃ out, run verProg t (fun _ => 0) s = some (false, out) := by
  have ⟨hw5, hlen_lt⟩ := ver_width_bounds z
  have hbv_10 : (BitVec.ofNat (verMachine.width z) 1 == BitVec.ofNat (verMachine.width z) 0) = false := by
    rw [bv_eq_iff_nat (by omega) (by omega)]; decide
  have hbv_01 : (BitVec.ofNat (verMachine.width z) 0 == BitVec.ofNat (verMachine.width z) 1) = false := by
    rw [bv_eq_iff_nat (by omega) (by omega)]; decide
  by_cases h3 : posX = 2 * L + 1
  · rw [h3, Nat.sub_self, List.take_zero]
    exact readBitX_eof hinv h3 hpc rfl (by omega)
  · have hlt3 : posX < 2 * L + 1 := by have := hinv.posX_le; omega
    have hz3 : posX < z.length := by have := hinv.endX_le; omega
    rw [slice_eq_cons hlt3 hinv.endX_le]
    obtain ⟨s71, hrun71, hpc71, hr10_71, _, hinv71⟩ :=
      readBitX_ok (t := t) hinv hlt3 hpc rfl rfl rfl (by omega) (by omega)
    rw [hrun71]
    cases hb3 : z[posX]'hz3
    · obtain ⟨t1, ht1⟩ : ∃ t1, t - 3 = t1 + 1 := ⟨t - 4, by omega⟩
      have hs71 : step verProg s71 = .go { s71 with pc := 72 } := by
        rw [step_ifEq hpc71 rfl, hr10_71, hinv71.r2_eq, hb3, Bool.toNat_false, hbv_01]; rfl
      rw [ht1, run_step_go hs71]
      by_cases h4 : posX + 1 = 2 * L + 1
      · rw [h4, Nat.sub_self, List.take_zero]
        exact readBitX_eof (evalInv_pc hinv71 72) h4 rfl rfl (by omega)
      · have hlt4 : posX + 1 < 2 * L + 1 := by omega
        have hz4 : posX + 1 < z.length := by have := hinv.endX_le; omega
        rw [slice_eq_cons hlt4 hinv.endX_le]
        obtain ⟨s75, hrun75, hpc75, hr10_75, _, hinv75⟩ :=
          readBitX_ok (t := t1) (evalInv_pc hinv71 72) hlt4 rfl rfl rfl rfl (by omega) (by omega)
        rw [hrun75]
        cases hb4 : z[posX + 1]'hz4
        · obtain ⟨t', ht'⟩ : ∃ t', t1 - 3 = t' + 1 := ⟨t1 - 4, by omega⟩
          have hs75 : step verProg s75 = .go { s75 with pc := L_REJECT } := by
            rw [step_ifEq hpc75 rfl, hr10_75, hinv75.r1_eq, hb4]; simp
          rw [ht', run_step_go hs75]; exact run_reject (by omega) rfl
        · obtain ⟨t2, ht2⟩ : ∃ t2, t1 - 3 = t2 + 1 := ⟨t1 - 4, by omega⟩
          have hs75 : step verProg s75 = .go { s75 with pc := 76 } := by
            rw [step_ifEq hpc75 rfl, hr10_75, hinv75.r1_eq, hb4, Bool.toNat_true, hbv_10]; rfl
          rw [ht2, run_step_go hs75]
          by_cases h5 : posX + 2 = 2 * L + 1
          · rw [h5, Nat.sub_self, List.take_zero]
            exact readBitX_eof (evalInv_pc hinv75 76) h5 rfl rfl (by omega)
          · have hlt5 : posX + 2 < 2 * L + 1 := by omega
            have hz5 : posX + 2 < z.length := by have := hinv.endX_le; omega
            rw [slice_eq_cons hlt5 hinv.endX_le]
            obtain ⟨s79, hrun79, hpc79, hr10_79, _, hinv79⟩ :=
              readBitX_ok (t := t2) (evalInv_pc hinv75 76) hlt5 rfl rfl rfl rfl (by omega) (by omega)
            rw [hrun79]
            cases hb5 : z[posX + 2]'hz5
            · obtain ⟨t3, ht3⟩ : ∃ t3, t2 - 3 = t3 + 1 := ⟨t2 - 4, by omega⟩
              have hs79 : step verProg s79 = .go { s79 with pc := 80 } := by
                rw [step_ifEq hpc79 rfl, hr10_79, hinv79.r2_eq, hb5, Bool.toNat_false, hbv_01]; rfl
              rw [ht3, run_step_go hs79]
              by_cases h6 : posX + 3 = 2 * L + 1
              · rw [h6, Nat.sub_self, List.take_zero]
                exact readBitX_eof (evalInv_pc hinv79 80) h6 rfl rfl (by omega)
              · have hlt6 : posX + 3 < 2 * L + 1 := by omega
                have hz6 : posX + 3 < z.length := by have := hinv.endX_le; omega
                rw [slice_eq_cons hlt6 hinv.endX_le]
                obtain ⟨s83, hrun83, hpc83, hr10_83, _, hinv83⟩ :=
                  readBitX_ok (t := t3) (evalInv_pc hinv79 80) hlt6 rfl rfl rfl rfl (by omega) (by omega)
                rw [hrun83]
                cases hb6 : z[posX + 3]'hz6
                · obtain ⟨t4, ht4⟩ : ∃ t4, t3 - 3 = t4 + 2 := ⟨t3 - 5, by omega⟩
                  have hs83 : step verProg s83 = .go { s83 with pc := 84 } := by
                    rw [step_ifEq hpc83 rfl, hr10_83, hinv83.r2_eq, hb6, Bool.toNat_false, hbv_01]; rfl
                  let s85 : State (verMachine.width z) :=
                    { s83 with pc := 85, reg := fun j => if j = 10 then BitVec.ofNat (verMachine.width z) 2 else s83.reg j }
                  have hs84 : step verProg { s83 with pc := 84 } = .go s85 := rfl
                  have hinv85 : EvalInv z L s85 (posX + 4) posY stk nextNode nodeOf env :=
                    evalInv_bump_posX hinv83 (le_refl _) hinv83.posX_le hinv83.lim_eq rfl
                      (fun j hj _ => by simp [s85, show j ≠ 10 by omega]) (by simp [s85, hinv83.r4_eq])
                  obtain ⟨sP, hrunP, hpcP, hinvP⟩ :=
                    pushOp_sim (t := t4) (op := .eitherL) hinv85 hstk_room
                      rfl (by simp [s85, Op.code]) rfl rfl rfl (by omega)
                  refine ⟨sP, ?_, hpcP, by omega, hinvP⟩
                  have hteq : t - 20 = t4 - 3 := by omega
                  rw [ht4, run_step_go hs83, run_step_go hs84, hrunP, hteq]
                · obtain ⟨t', ht'⟩ : ∃ t', t3 - 3 = t' + 1 := ⟨t3 - 4, by omega⟩
                  have hs83 : step verProg s83 = .go { s83 with pc := L_REJECT } := by
                    rw [step_ifEq hpc83 rfl, hr10_83, hinv83.r2_eq, hb6]; simp
                  rw [ht', run_step_go hs83]; exact run_reject (by omega) rfl
            · obtain ⟨t', ht'⟩ : ∃ t', t2 - 3 = t' + 1 := ⟨t2 - 4, by omega⟩
              have hs79 : step verProg s79 = .go { s79 with pc := L_REJECT } := by
                rw [step_ifEq hpc79 rfl, hr10_79, hinv79.r2_eq, hb5]; simp
              rw [ht', run_step_go hs79]; exact run_reject (by omega) rfl
    · obtain ⟨t', ht'⟩ : ∃ t', t - 3 = t' + 1 := ⟨t - 4, by omega⟩
      have hs71 : step verProg s71 = .go { s71 with pc := L_REJECT } := by
        rw [step_ifEq hpc71 rfl, hr10_71, hinv71.r2_eq, hb3]; simp
      rw [ht', run_step_go hs71]; exact run_reject (by omega) rfl

/-- Main simulation of `evalRun` (`L_PARSE` and `L_REDUCE`) by strong induction on `evalMeasure`. -/
private lemma eval_sim (z : Bits) (L : Nat) :
    ∀ (m : Nat) (mode : Mode) (posX posY nextNode t : Nat)
      (s : State (verMachine.width z)) (stk : List Op)
      (nodeOf : Bits → Option Nat) (env : Bits → Option Bool),
      evalMeasure mode ((z.drop posX).take (2 * L + 1 - posX)) stk ≤ m →
      EvalInv z L s posX posY stk nextNode nodeOf env →
      (match mode with
       | .parse => s.pc = L_PARSE
       | .reduce val => s.pc = L_REDUCE ∧ s.reg 9 = BitVec.ofNat (verMachine.width z) val.toNat) →
      20 * m + 40 ≤ t →
      ∃ out, run verProg t (fun _ => 0) s =
        some (evalRun mode ((z.drop posX).take (2 * L + 1 - posX)) (z.drop posY) stk env, out) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro mode posX posY nextNode t s stk nodeOf env hm hinv hpc ht
    have ⟨hw5, hlen_lt⟩ := ver_width_bounds z
    have hx_len : ((z.drop posX).take (2 * L + 1 - posX)).length = 2 * L + 1 - posX := by
      rw [List.length_take, List.length_drop]; have := hinv.endX_le; omega
    cases mode with
    | reduce val =>
      have hred := reduce_step_sim (t := t) hinv hpc.1 hpc.2 (by omega)
      cases stk with
      | nil => rw [evalRun]; exact hred
      | cons op stk' =>
        cases op with
        | neg =>
          obtain ⟨s', d, hd, hrun, hpc', hr9', hinv'⟩ := hred
          rw [hrun, evalRun]
          have hm' : evalMeasure (.reduce (!val)) ((z.drop posX).take (2 * L + 1 - posX)) stk' < m := by
            simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight] at hm ⊢; omega
          exact ih _ hm' (.reduce (!val)) posX posY nextNode (t - d) s' stk' nodeOf env (le_refl _)
            hinv' ⟨hpc', hr9'⟩ (by simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight] at hm ⊢; omega)
        | bothL =>
          obtain ⟨s', d, hd, hrun, hpc', hinv'⟩ := hred
          rw [hrun, evalRun]
          have hm' : evalMeasure .parse ((z.drop posX).take (2 * L + 1 - posX)) (.bothR val :: stk') < m := by
            simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight] at hm ⊢; omega
          exact ih _ hm' .parse posX posY nextNode (t - d) s' (.bothR val :: stk') nodeOf env (le_refl _)
            hinv' hpc' (by simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight] at hm ⊢; omega)
        | eitherL =>
          obtain ⟨s', d, hd, hrun, hpc', hinv'⟩ := hred
          rw [hrun, evalRun]
          have hm' : evalMeasure .parse ((z.drop posX).take (2 * L + 1 - posX)) (.eitherR val :: stk') < m := by
            simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight] at hm ⊢; omega
          exact ih _ hm' .parse posX posY nextNode (t - d) s' (.eitherR val :: stk') nodeOf env (le_refl _)
            hinv' hpc' (by simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight] at hm ⊢; omega)
        | bothR a =>
          obtain ⟨s', d, hd, hrun, hpc', hr9', hinv'⟩ := hred
          rw [hrun, evalRun]
          have hm' : evalMeasure (.reduce (a && val)) ((z.drop posX).take (2 * L + 1 - posX)) stk' < m := by
            simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight] at hm ⊢; omega
          exact ih _ hm' (.reduce (a && val)) posX posY nextNode (t - d) s' stk' nodeOf env (le_refl _)
            hinv' ⟨hpc', hr9'⟩ (by simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight] at hm ⊢; omega)
        | eitherR a =>
          obtain ⟨s', d, hd, hrun, hpc', hr9', hinv'⟩ := hred
          rw [hrun, evalRun]
          have hm' : evalMeasure (.reduce (a || val)) ((z.drop posX).take (2 * L + 1 - posX)) stk' < m := by
            simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight] at hm ⊢; omega
          exact ih _ hm' (.reduce (a || val)) posX posY nextNode (t - d) s' stk' nodeOf env (le_refl _)
            hinv' ⟨hpc', hr9'⟩ (by simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight] at hm ⊢; omega)
    | parse =>
      have hbv_10 : (BitVec.ofNat (verMachine.width z) 1 == BitVec.ofNat (verMachine.width z) 0) = false := by
        rw [bv_eq_iff_nat (by omega) (by omega)]; decide
      by_cases h0 : posX = 2 * L + 1
      · rw [h0, Nat.sub_self, List.take_zero]; simp only [evalRun]
        exact readBitX_eof hinv h0 hpc rfl (by omega)
      · have hlt0 : posX < 2 * L + 1 := by have := hinv.posX_le; omega
        have hz0 : posX < z.length := by have := hinv.endX_le; omega
        rw [slice_eq_cons hlt0 hinv.endX_le]
        obtain ⟨s39, hrun39, hpc39, hr10_39, _, hinv39⟩ := readBitX_ok (t := t) hinv hlt0 hpc rfl rfl rfl (by omega) (by omega)
        rw [hrun39]
        cases hb0 : z[posX]'hz0
        · simp only [evalRun]
          obtain ⟨t', ht'⟩ : ∃ t', t - 3 = t' + 1 := ⟨t - 4, by omega⟩
          have hs39 : step verProg s39 = .go { s39 with pc := L_REJECT } := by
            rw [step_ifEq hpc39 rfl, hr10_39, hinv39.r1_eq, hb0]; simp
          rw [ht', run_step_go hs39]; exact run_reject (by omega) rfl
        · obtain ⟨t4, ht4⟩ : ∃ t4, t - 3 = t4 + 1 := ⟨t - 4, by omega⟩
          have hs39 : step verProg s39 = .go { s39 with pc := 40 } := by
            rw [step_ifEq hpc39 rfl, hr10_39, hinv39.r1_eq, hb0, Bool.toNat_true, hbv_10]; rfl
          rw [ht4, run_step_go hs39]
          by_cases h1 : posX + 1 = 2 * L + 1
          · rw [h1, Nat.sub_self, List.take_zero]; simp only [evalRun]
            exact readBitX_eof (evalInv_pc hinv39 40) h1 rfl rfl (by omega)
          · have hlt1 : posX + 1 < 2 * L + 1 := by omega
            have hz1 : posX + 1 < z.length := by have := hinv.endX_le; omega
            rw [slice_eq_cons hlt1 hinv.endX_le]
            obtain ⟨s43, hrun43, hpc43, hr10_43, _, hinv43⟩ := readBitX_ok (t := t4) (evalInv_pc hinv39 40) hlt1 rfl rfl rfl rfl (by omega) (by omega)
            rw [hrun43]
            cases hb1 : z[posX + 1]'hz1
            · obtain ⟨t8, ht8⟩ : ∃ t8, t4 - 3 = t8 + 1 := ⟨t4 - 4, by omega⟩
              have hs43 : step verProg s43 = .go { s43 with pc := 45 } := by
                rw [step_ifEq hpc43 rfl, hr10_43, hinv43.r1_eq, hb1]; simp
              rw [ht8, run_step_go hs43]
              by_cases h2 : posX + 2 = 2 * L + 1
              · rw [h2, Nat.sub_self, List.take_zero]; simp only [evalRun]
                exact readBitX_eof (evalInv_pc hinv43 45) h2 rfl rfl (by omega)
              · have hlt2 : posX + 2 < 2 * L + 1 := by omega
                have hz2 : posX + 2 < z.length := by have := hinv.endX_le; omega
                rw [slice_eq_cons hlt2 hinv.endX_le]
                obtain ⟨s48, hrun48, hpc48, hr10_48, _, hinv48⟩ := readBitX_ok (t := t8) (evalInv_pc hinv43 45) hlt2 rfl rfl rfl rfl (by omega) (by omega)
                rw [hrun48]
                cases hb2 : z[posX + 2]'hz2
                · -- `100` = VAR
                  obtain ⟨t12, ht12⟩ : ∃ t12, t8 - 3 = t12 + 1 := ⟨t8 - 4, by omega⟩
                  have hs48 : step verProg s48 = .go { s48 with pc := L_VAR } := by
                    rw [step_ifEq hpc48 rfl, hr10_48, hinv48.r1_eq, hb2]; simp
                  rw [ht12, run_step_go hs48, evalRun_parse_var]
                  have hvp := var_parse_sim (evalInv_pc hinv48 L_VAR) rfl (t := t12) (by
                    simp only [evalMeasure, Mode.weight, hx_len] at hm; omega)
                  cases hpcn : parseCodeNat ((z.drop (posX + 3)).take (2 * L + 1 - (posX + 3))) with
                  | none => rw [hpcn] at hvp; exact hvp
                  | some pr =>
                    rcases pr with ⟨bs, restX⟩
                    rw [hpcn] at hvp; dsimp only at hvp ⊢
                    have hrest_eq : restX = (z.drop (posX + 3 + (2 * bs.length + 1))).take (2 * L + 1 - (posX + 3 + (2 * bs.length + 1))) := by
                      have ⟨hblen, hbcan, hxs_eq, _⟩ := parseCodeNat_some hpcn
                      have hcode_len : (codeNat (unsigned bs)).length = 2 * bs.length + 1 := by
                        unfold codeNat pack; rw [bin_unsigned_eq hblen hbcan]; simp; omega
                      have hdrop : ((z.drop (posX + 3)).take (2 * L + 1 - (posX + 3))).drop (2 * bs.length + 1) = restX := by
                        rw [hxs_eq]; exact List.drop_left' hcode_len
                      rw [← hdrop, List.drop_take, List.drop_drop]
                      have hsub : 2 * L + 1 - (posX + 3) - (2 * bs.length + 1) = 2 * L + 1 - (posX + 3 + (2 * bs.length + 1)) := by omega
                      rw [hsub]
                    cases hy : z.drop posY with
                    | nil => rw [hy] at hvp; exact hvp
                    | cons yb ys' =>
                      rw [hy] at hvp; dsimp only at hvp ⊢
                      have hys'_eq : ys' = z.drop (posY + 1) := by
                        have hpy_lt : posY < z.length := by
                          by_contra hge; rw [List.drop_eq_nil_iff.mpr (by omega)] at hy; cases hy
                        rw [List.drop_eq_getElem_cons hpy_lt] at hy
                        exact (List.cons.inj hy).2.symm
                      cases he : env bs with
                      | none =>
                        rw [he] at hvp; dsimp only at hvp ⊢
                        obtain ⟨sR, d, nextNode', nodeOf', hd, hrunR, hpcR, hr9R, hleR, hinvR⟩ := hvp
                        rw [hrunR, hrest_eq, hys'_eq]
                        have hm' : evalMeasure (.reduce yb) ((z.drop (posX + 3 + (2 * bs.length + 1))).take (2 * L + 1 - (posX + 3 + (2 * bs.length + 1)))) stk < m := by
                          simp only [evalMeasure, Mode.weight, List.length_take, List.length_drop, hx_len] at hm ⊢; have := hinv.endX_le; omega
                        exact ih _ hm' (.reduce yb) (posX + 3 + (2 * bs.length + 1)) (posY + 1) nextNode' (t12 - d) sR stk nodeOf'
                          (Function.update env bs (some yb)) (le_refl _) hinvR ⟨hpcR, hr9R⟩
                          (by simp only [evalMeasure, Mode.weight, List.length_take, List.length_drop, hx_len] at hm ⊢; have := hinv.endX_le; omega)
                      | some old =>
                        rw [he] at hvp; dsimp only at hvp ⊢
                        by_cases hold : old = yb
                        · rw [if_pos hold] at hvp ⊢
                          obtain ⟨sR, d, nextNode', nodeOf', hd, hrunR, hpcR, hr9R, hleR, hinvR⟩ := hvp
                          rw [hrunR, hrest_eq, hys'_eq]
                          have hm' : evalMeasure (.reduce yb) ((z.drop (posX + 3 + (2 * bs.length + 1))).take (2 * L + 1 - (posX + 3 + (2 * bs.length + 1)))) stk < m := by
                            simp only [evalMeasure, Mode.weight, List.length_take, List.length_drop, hx_len] at hm ⊢; have := hinv.endX_le; omega
                          exact ih _ hm' (.reduce yb) (posX + 3 + (2 * bs.length + 1)) (posY + 1) nextNode' (t12 - d) sR stk nodeOf' env
                            (le_refl _) hinvR ⟨hpcR, hr9R⟩
                            (by simp only [evalMeasure, Mode.weight, List.length_take, List.length_drop, hx_len] at hm ⊢; have := hinv.endX_le; omega)
                        · rw [if_neg hold] at hvp ⊢; exact hvp
                · -- `101` = CONST
                  obtain ⟨t12, ht12⟩ : ∃ t12, t8 - 3 = t12 + 1 := ⟨t8 - 4, by omega⟩
                  have hs48 : step verProg s48 = .go { s48 with pc := 49 } := by
                    rw [step_ifEq hpc48 rfl, hr10_48, hinv48.r1_eq, hb2, Bool.toNat_true, hbv_10]; rfl
                  rw [ht12, run_step_go hs48]
                  by_cases h3 : posX + 3 = 2 * L + 1
                  · rw [h3, Nat.sub_self, List.take_zero]; simp only [evalRun]
                    exact readBitX_eof (evalInv_pc hinv48 49) h3 rfl rfl (by omega)
                  · have hlt3 : posX + 3 < 2 * L + 1 := by omega
                    have hz3 : posX + 3 < z.length := by have := hinv.endX_le; omega
                    rw [slice_eq_cons hlt3 hinv.endX_le]
                    obtain ⟨s52, hrun52, hpc52, hr9_52, _, hinv52⟩ :=
                      readBitX_ok (t := t12) (evalInv_pc hinv48 49) hlt3 rfl rfl rfl rfl (by omega) (by omega)
                    obtain ⟨t16, ht16⟩ : ∃ t16, t12 - 3 = t16 + 1 := ⟨t12 - 4, by omega⟩
                    have hs52 : step verProg s52 = .go { s52 with pc := L_REDUCE } := step_jump hpc52 rfl
                    rw [hrun52, ht16, run_step_go hs52, evalRun]
                    have hm' : evalMeasure (.reduce (z[posX + 3]'hz3)) ((z.drop (posX + 4)).take (2 * L + 1 - (posX + 4))) stk < m := by
                      simp only [evalMeasure, Mode.weight, List.length_take, List.length_drop, hx_len] at hm ⊢; have := hinv.endX_le; omega
                    exact ih _ hm' (.reduce (z[posX + 3]'hz3)) (posX + 4) posY nextNode t16 { s52 with pc := L_REDUCE } stk nodeOf env
                      (le_refl _) (evalInv_pc hinv52 L_REDUCE) ⟨rfl, hr9_52⟩
                      (by simp only [evalMeasure, Mode.weight, List.length_take, List.length_drop, hx_len] at hm ⊢; have := hinv.endX_le; omega)
            · -- `11...`
              obtain ⟨t9, ht9⟩ : ∃ t9, t4 - 3 = t9 + 2 := ⟨t4 - 5, by omega⟩
              have hs43 : step verProg s43 = .go { s43 with pc := 44 } := by
                rw [step_ifEq hpc43 rfl, hr10_43, hinv43.r1_eq, hb1, Bool.toNat_true, hbv_10]; rfl
              have hs44 : step verProg { s43 with pc := 44 } = .go { s43 with pc := L_TAG11 } := step_jump rfl rfl
              rw [ht9, run_step_go hs43, run_step_go hs44]
              by_cases h2 : posX + 2 = 2 * L + 1
              · rw [h2, Nat.sub_self, List.take_zero]; simp only [evalRun]
                exact readBitX_eof (evalInv_pc hinv43 L_TAG11) h2 rfl rfl (by omega)
              · have hlt2 : posX + 2 < 2 * L + 1 := by omega
                have hz2 : posX + 2 < z.length := by have := hinv.endX_le; omega
                rw [slice_eq_cons hlt2 hinv.endX_le]
                obtain ⟨s56, hrun56, hpc56, hr10_56, _, hinv56⟩ :=
                  readBitX_ok (t := t9) (evalInv_pc hinv43 L_TAG11) hlt2 rfl rfl rfl rfl (by omega) (by omega)
                rw [hrun56]
                cases hb2 : z[posX + 2]'hz2
                · -- `110...`
                  obtain ⟨t13, ht13⟩ : ∃ t13, t9 - 3 = t13 + 1 := ⟨t9 - 4, by omega⟩
                  have hs56 : step verProg s56 = .go { s56 with pc := 58 } := by
                    rw [step_ifEq hpc56 rfl, hr10_56, hinv56.r1_eq, hb2]; simp
                  rw [ht13, run_step_go hs56]
                  by_cases h3 : posX + 3 = 2 * L + 1
                  · rw [h3, Nat.sub_self, List.take_zero]; simp only [evalRun]
                    exact readBitX_eof (evalInv_pc hinv56 58) h3 rfl rfl (by omega)
                  · have hlt3 : posX + 3 < 2 * L + 1 := by omega
                    have hz3 : posX + 3 < z.length := by have := hinv.endX_le; omega
                    rw [slice_eq_cons hlt3 hinv.endX_le]
                    obtain ⟨s61, hrun61, hpc61, hr10_61, _, hinv61⟩ :=
                      readBitX_ok (t := t13) (evalInv_pc hinv56 58) hlt3 rfl rfl rfl rfl (by omega) (by omega)
                    rw [hrun61]
                    cases hb3 : z[posX + 3]'hz3
                    · simp only [evalRun]
                      obtain ⟨t', ht'⟩ : ∃ t', t13 - 3 = t' + 1 := ⟨t13 - 4, by omega⟩
                      have hs61 : step verProg s61 = .go { s61 with pc := L_REJECT } := by
                        rw [step_ifEq hpc61 rfl, hr10_61, hinv61.r1_eq, hb3]; simp
                      rw [ht', run_step_go hs61]; exact run_reject (by omega) rfl
                    · obtain ⟨t17, ht17⟩ : ∃ t17, t13 - 3 = t17 + 1 := ⟨t13 - 4, by omega⟩
                      have hs61 : step verProg s61 = .go { s61 with pc := 62 } := by
                        rw [step_ifEq hpc61 rfl, hr10_61, hinv61.r1_eq, hb3, Bool.toNat_true, hbv_10]; rfl
                      rw [ht17, run_step_go hs61]
                      by_cases h4 : posX + 4 = 2 * L + 1
                      · rw [h4, Nat.sub_self, List.take_zero]; simp only [evalRun]
                        exact readBitX_eof (evalInv_pc hinv61 62) h4 rfl rfl (by omega)
                      · have hlt4 : posX + 4 < 2 * L + 1 := by omega
                        have hz4 : posX + 4 < z.length := by have := hinv.endX_le; omega
                        rw [slice_eq_cons hlt4 hinv.endX_le]
                        obtain ⟨s65, hrun65, hpc65, hr10_65, _, hinv65⟩ :=
                          readBitX_ok (t := t17) (evalInv_pc hinv61 62) hlt4 rfl rfl rfl rfl (by omega) (by omega)
                        rw [hrun65]
                        cases hb4 : z[posX + 4]'hz4
                        · -- `11010` = NEG
                          obtain ⟨sP, hrunP, hpcP, hinvP⟩ :=
                            pushOp_sim (t := t17 - 3) (op := .neg) hinv65 (by have := hinv.stk_le; have := hinv.posX_ge; omega)
                              hpc65 (by simpa [hb4, Op.code] using hr10_65) rfl rfl rfl (by omega)
                          rw [hrunP, evalRun]
                          have hm' : evalMeasure .parse ((z.drop (posX + 5)).take (2 * L + 1 - (posX + 5))) (.neg :: stk) < m := by
                            simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight, List.length_take, List.length_drop, hx_len] at hm ⊢; have := hinv.endX_le; omega
                          exact ih _ hm' .parse (posX + 5) posY nextNode (t17 - 3 - 3) sP (.neg :: stk) nodeOf env
                            (le_refl _) hinvP hpcP
                            (by simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight, List.length_take, List.length_drop, hx_len] at hm ⊢; have := hinv.endX_le; omega)
                        · -- `11011` = BOTH
                          obtain ⟨sP, hrunP, hpcP, hinvP⟩ :=
                            pushOp_sim (t := t17 - 3) (op := .bothL) hinv65 (by have := hinv.stk_le; have := hinv.posX_ge; omega)
                              hpc65 (by simpa [hb4, Op.code] using hr10_65) rfl rfl rfl (by omega)
                          rw [hrunP, evalRun]
                          have hm' : evalMeasure .parse ((z.drop (posX + 5)).take (2 * L + 1 - (posX + 5))) (.bothL :: stk) < m := by
                            simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight, List.length_take, List.length_drop, hx_len] at hm ⊢; have := hinv.endX_le; omega
                          exact ih _ hm' .parse (posX + 5) posY nextNode (t17 - 3 - 3) sP (.bothL :: stk) nodeOf env
                            (le_refl _) hinvP hpcP
                            (by simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight, List.length_take, List.length_drop, hx_len] at hm ⊢; have := hinv.endX_le; omega)
                · -- `111...` = delegate to `parse_either_sim`!
                  obtain ⟨t14, ht14⟩ : ∃ t14, t9 - 3 = t14 + 2 := ⟨t9 - 5, by omega⟩
                  have hs56 : step verProg s56 = .go { s56 with pc := 57 } := by
                    rw [step_ifEq hpc56 rfl, hr10_56, hinv56.r1_eq, hb2, Bool.toNat_true, hbv_10]; rfl
                  have hs57 : step verProg { s56 with pc := 57 } = .go { s56 with pc := L_TAG111 } := step_jump rfl rfl
                  rw [ht14, run_step_go hs56, run_step_go hs57]
                  have heit := parse_either_sim (evalInv_pc hinv56 L_TAG111)
                    (by have := hinv.stk_le; have := hinv.posX_ge; omega) rfl (t := t14) (by omega)
                  match hrest : (z.drop (posX + 3)).take (2 * L + 1 - (posX + 3)) with
                  | false :: true :: false :: false :: tl =>
                    rw [hrest] at heit; dsimp only at heit
                    obtain ⟨sP, hrunP, hpcP, hleP, hinvP⟩ := heit
                    have htl_eq : tl = (z.drop (posX + 7)).take (2 * L + 1 - (posX + 7)) := by
                      have hdrop : ((z.drop (posX + 3)).take (2 * L + 1 - (posX + 3))).drop 4 = tl := by rw [hrest]; rfl
                      rw [← hdrop, List.drop_take, List.drop_drop]
                      have hadd : posX + 3 + 4 = posX + 7 := by omega
                      have hsub : 2 * L + 1 - (posX + 3) - 4 = 2 * L + 1 - (posX + 7) := by omega
                      rw [hadd, hsub]
                    rw [hrunP, evalRun, htl_eq]
                    have hm' : evalMeasure .parse ((z.drop (posX + 7)).take (2 * L + 1 - (posX + 7))) (.eitherL :: stk) < m := by
                      simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight, List.length_take, List.length_drop, hx_len] at hm ⊢; have := hinv.endX_le; omega
                    exact ih _ hm' .parse (posX + 7) posY nextNode (t14 - 20) sP (.eitherL :: stk) nodeOf env
                      (le_refl _) (by simpa [show posX + 3 + 4 = posX + 7 by omega] using hinvP) hpcP
                      (by simp only [evalMeasure, stackWeight_cons, Op.weight, Mode.weight, List.length_take, List.length_drop, hx_len] at hm ⊢; have := hinv.endX_le; omega)
                  | [] | [false] | [true] | false :: false :: _ | true :: _ :: _
                  | false :: true :: [] | false :: true :: true :: _
                  | false :: true :: false :: [] | false :: true :: false :: true :: _ =>
                    rw [hrest] at heit; simp only [evalRun]; exact heit

private lemma verMachine_correct (z : Bits) :
    verMachine.CorrectWithin Check z (100 * (z.length + 1)) := by
  refine ⟨evalCheck z, ?_⟩
  obtain ⟨s20, dU, hdU, hrunU, hpc20, hlim20, hr0, hr1, hr2, hmem_lo, hmem_hi⟩ :=
    unpack_sim z (100 * (z.length + 1)) (by omega)
  let s21 : State (verMachine.width z) :=
    { s20 with pc := L_SPLIT_LOOP, reg := fun j => if j = 4 then BitVec.ofNat (verMachine.width z) 0 else s20.reg j }
  have hs20 : step verProg s20 = .go s21 := by rw [step_lit hpc20 rfl]
  have hsp := split_loop_sim z z.length 0 s21 (100 * (z.length + 1) - dU - 1)
    (by omega) (Nat.zero_le _) rfl hlim20
    (by simp [s21, hr0]) (by simp [s21, hr1]) (by simp [s21, hr2]) (by simp [s21])
    hmem_lo hmem_hi (by omega)
  simp only [List.drop_zero, Nat.zero_add] at hsp
  have hpre : verMachine.exec z (100 * (z.length + 1)) =
      run verProg (100 * (z.length + 1) - dU - 1) (fun _ => 0) s21 := by
    rw [hrunU]
    have h1 : 100 * (z.length + 1) - dU = (100 * (z.length + 1) - dU - 1) + 1 := by omega
    rw [h1, run_step_go hs20]; rfl
  have hev := evalCheck_iff_Check z
  unfold evalCheck splitPair at hev ⊢
  have hto_spec := takeOnes_spec z
  rcases hto : takeOnes z with ⟨L, tl⟩
  rw [hto] at hsp hto_spec hev
  rcases tl with _ | ⟨b0, rest⟩
  · obtain ⟨out, hout⟩ := hsp
    exact ⟨out, hpre.trans hout, by simpa using hev⟩
  · cases b0
    · simp only at hsp hev ⊢
      by_cases hfit : L ≤ rest.length
      · rw [if_pos hfit] at hsp hev ⊢
        obtain ⟨sP, dS, hdS, hrunS, hpcP, hinvP⟩ := hsp
        have hrest_eq : rest = z.drop (L + 1) := by
          rw [hto_spec.1, show List.replicate L true ++ false :: rest = (List.replicate L true ++ [false]) ++ rest by simp]
          exact (List.drop_left' (by simp)).symm
        have hx_eq : rest.take L = (z.drop (L + 1)).take (2 * L + 1 - (L + 1)) := by
          rw [hrest_eq]; congr 1; omega
        have hy_eq : rest.drop L = z.drop (2 * L + 1) := by
          rw [hrest_eq, List.drop_drop]; congr 1; omega
        have hm_le : evalMeasure .parse ((z.drop (L + 1)).take (2 * L + 1 - (L + 1))) [] ≤ 3 * z.length + 1 := by
          simp only [evalMeasure, stackWeight, List.map_nil, List.sum_nil, Mode.weight, List.length_take, List.length_drop]
          have := hinvP.endX_le; omega
        obtain ⟨out, hout⟩ := eval_sim z L (3 * z.length + 1) .parse (L + 1) (2 * L + 1) 2
          (100 * (z.length + 1) - dU - 1 - dS) sP []
          (fun bs => if bs = [] then some 1 else none) (fun _ => none)
          hm_le hinvP hpcP (by omega)
        refine ⟨out, ?_, ?_⟩
        · rw [hpre, hrunS, hout, hx_eq, hy_eq]
        · exact hev
      · rw [if_neg hfit] at hsp hev ⊢
        obtain ⟨out, hout⟩ := hsp
        exact ⟨out, hpre.trans hout, hev⟩
    · obtain ⟨out, hout⟩ := hsp
      exact ⟨out, hpre.trans hout, by simpa using hev⟩

theorem _root_.solution :
    Check ∈ DTIME (fun n => n) ∧
    ∀ x : Bits, SAT x ↔ ∃ y : Bits, y.length ≤ x.length ∧ Check (pair x y) :=
  ⟨⟨verMachine, 100, by decide, verMachine_correct⟩, sat_iff_exists_check⟩

end LinearSATVer

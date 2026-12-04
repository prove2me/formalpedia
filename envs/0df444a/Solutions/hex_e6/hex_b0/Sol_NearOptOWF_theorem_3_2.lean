-- Prove2me | solution 1 for NearOptOWF.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:33:52.186987+00:00
-- url     : https://prove2.me/submissions/428c49f5-e4d7-4d8b-9163-b0daba8b1904

import Mathlib
import Definitions.hex_0c.hex_6d.Def_LaconicBarrier_InIP
import Definitions.hex_2c.hex_79.Def_LaconicBarrier_InCoAMPoly
import Definitions.hex_1e.hex_ad.Def_NearOptOWF_NPNotSubsetIoCoAM
import Definitions.hex_5d.hex_5a.Def_NearOptOWF_SubexpIOExists
import Definitions.hex_d7.hex_e1.Def_NearOptOWF_FunFamily_IsEfficient
import Definitions.hex_3c.hex_42.Def_NearOptOWF_Inverter_IsPPT
import Definitions.hex_29.hex_18.Def_NearOptOWF_invProb
import Definitions.hex_4f.hex_7b.Def_NearOptOWF_IsPolyLen
import Definitions.hex_99.hex_57.Def_NearOptOWF_nmCAPPYes
import Definitions.hex_35.hex_cc.Def_NearOptOWF_nmCAPPNo
import Definitions.hex_7f.hex_a2.Def_NearOptOWF_NmCAPPInst_enc

section
/-!
In `LaconicBarrier.IPVerifier` the number of coins `coins : I → ℕ` is an arbitrary function of the
input, and the machine that computes the verifier's steps reads the coin string. So the *length* of
the coin string is free advice: one coin on yes-instances, none on no-instances, and a three-state
machine that looks whether the coin string is empty decides any promise problem.
-/

namespace NearOptOWF
open LaconicBarrier KarpLiptonOM

namespace Dev.Advice

/-- The five possible outputs. -/
def outList : Fin 5 → List Bool
  | 0 => QAdvFew.PoQOracle.tup [[false], []]
  | 1 => QAdvFew.PoQOracle.tup [[false], [false]]
  | 2 => QAdvFew.PoQOracle.tup [[false], [true]]
  | 3 => QAdvFew.PoQOracle.tup [[true], [false]]
  | 4 => QAdvFew.PoQOracle.tup [[true], [true]]

lemma outList_len (o : Fin 5) : (outList o).length ≤ 8 := by
  revert o; decide

/-- States: skip `c + 1` separators; read the coin; expect a separator; look at the third component;
write the output backwards; accept; and the unused special states. -/
inductive St (j : ℕ)
  | skip (c : Fin (j + 1))
  | coin
  | sep (b : Bool)
  | third (b : Option Bool)
  | write (o : Fin 5) (i : Fin 9)
  | acc
  | rej
  | query
  | yes
  | no
  deriving DecidableEq

def stEquiv (j : ℕ) : St j ≃ (Fin (j + 1)) ⊕ Unit ⊕ Bool ⊕ Option Bool ⊕ (Fin 5 × Fin 9) ⊕ Fin 5 where
  toFun
    | .skip c => .inl c
    | .coin => .inr (.inl ())
    | .sep b => .inr (.inr (.inl b))
    | .third b => .inr (.inr (.inr (.inl b)))
    | .write o i => .inr (.inr (.inr (.inr (.inl (o, i)))))
    | .acc => .inr (.inr (.inr (.inr (.inr 0))))
    | .rej => .inr (.inr (.inr (.inr (.inr 1))))
    | .query => .inr (.inr (.inr (.inr (.inr 2))))
    | .yes => .inr (.inr (.inr (.inr (.inr 3))))
    | .no => .inr (.inr (.inr (.inr (.inr 4))))
  invFun
    | .inl c => .skip c
    | .inr (.inl _) => .coin
    | .inr (.inr (.inl b)) => .sep b
    | .inr (.inr (.inr (.inl b))) => .third b
    | .inr (.inr (.inr (.inr (.inl (o, i))))) => .write o i
    | .inr (.inr (.inr (.inr (.inr k)))) => ![St.acc, St.rej, St.query, St.yes, St.no] k
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with c | u | b | b | ⟨o, i⟩ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · fin_cases k <;> rfl

instance (j : ℕ) : Fintype (St j) := Fintype.ofEquiv _ (stEquiv j).symm

/-- The output code after the third component has been inspected. -/
def kind (b : Option Bool) (thirdEmpty : Bool) : Fin 5 :=
  if thirdEmpty then
    match b with
    | none => 0
    | some false => 1
    | some true => 2
  else
    match b with
    | none => 3
    | some _ => 4

abbrev Sym := Option (Option Bool)

def mvR : CookPvsNP.Move := .right
def mvL : CookPvsNP.Move := .left

/-- The transition function; `a` is the scanned work symbol. -/
def delta (j : ℕ) (q : St j) (a : Sym) : St j × Sym × CookPvsNP.Move :=
  match q with
  | .skip c =>
    match a with
    | some none =>
      if h : c.val = 0 then (.coin, a, mvR) else (.skip ⟨c.val - 1, by omega⟩, a, mvR)
    | _ => (.skip c, a, mvR)
  | .coin =>
    match a with
    | some (some b) => (.sep b, a, mvR)
    | _ => (.third none, a, mvR)
  | .sep b => (.third (some b), a, mvR)
  | .third b =>
    (.write (kind b (decide (a = none))) 0, some none, mvL)
  | .write o i =>
    if h : i.val < (outList o).length then
      (.write o ⟨i.val + 1, by have := outList_len o; omega⟩,
        some (some ((outList o).reverse.getD i.val false)), mvL)
    else (.acc, a, mvR)
  | s => (s, a, mvR)

@[reducible] def mach (j : ℕ) : OracleTM where
  Γ := Option Bool
  ι := Function.Embedding.refl _
  Q := St j
  q₀ := if h : 0 < j then .skip ⟨j - 1, by omega⟩ else .coin
  qaccept := .acc
  qreject := .rej
  qquery := .query
  qyes := .yes
  qno := .no
  accept_ne_reject := by simp
  δ q a _ := ((delta j q a).1, ((delta j q a).2.1, (delta j q a).2.2), (none, .right))

/-- The tape with `L` to the left (nearest first) and `S` from the head rightwards. -/
def tp (L S : List Sym) : Tape (Option Bool) := ⟨L, S.headD none, S.tail⟩

/-- A configuration is described by its state, left part and right part. -/
def Reach (j : ℕ) (n : ℕ) (s : St j) (L S : List Sym) (s' : St j) (L' S' : List Sym) : Prop :=
  ∀ Q : Tape (Option Bool), ∃ Q', ((mach j).step ∅)^[n] ⟨s, tp L S, Q⟩ = ⟨s', tp L' S', Q'⟩

lemma Reach.refl (j : ℕ) (s : St j) (L S : List Sym) : Reach j 0 s L S s L S :=
  fun Q => ⟨Q, rfl⟩

lemma Reach.trans {j m n : ℕ} {s s' s'' : St j} {L S L' S' L'' S'' : List Sym}
    (h1 : Reach j m s L S s' L' S') (h2 : Reach j n s' L' S' s'' L'' S'') :
    Reach j (m + n) s L S s'' L'' S'' := by
  intro Q
  obtain ⟨Q1, e1⟩ := h1 Q
  obtain ⟨Q2, e2⟩ := h2 Q1
  refine ⟨Q2, ?_⟩
  rw [Nat.add_comm, Function.iterate_add_apply, e1, e2]

/-- The live states. -/
def Live {j : ℕ} (s : St j) : Prop := s ≠ .acc ∧ s ≠ .rej ∧ s ≠ .query

lemma step_eq {j : ℕ} (s : St j) (hs : Live s) (w Q : Tape (Option Bool)) :
    (mach j).step ∅ ⟨s, w, Q⟩ =
      ⟨(delta j s w.head).1, w.move (delta j s w.head).2.1 (delta j s w.head).2.2,
        Q.move none .right⟩ := by
  unfold OracleTM.step
  rw [if_neg (show ¬(s = St.acc ∨ s = St.rej) from not_or.2 ⟨hs.1, hs.2.1⟩),
    if_neg (show ¬(s = St.query) from hs.2.2)]


lemma one_right {j : ℕ} (s s' : St j) (hs : Live s) (L S : List Sym) (a : Sym)
    (hd : delta j s (S.headD none) = (s', a, mvR)) : Reach j 1 s L S s' (a :: L) S.tail := by
  intro Q
  refine ⟨Q.move none .right, ?_⟩
  rw [Function.iterate_one, step_eq s hs]
  have : (tp L S).head = S.headD none := rfl
  rw [this, hd]
  simp only [tp, mvR, Tape.move]

lemma one_left {j : ℕ} (s s' : St j) (hs : Live s) (L S : List Sym) (a : Sym)
    (hd : delta j s (S.headD none) = (s', a, mvL)) :
    Reach j 1 s L S s' L.tail (L.headD none :: a :: S.tail) := by
  intro Q
  refine ⟨Q.move none .right, ?_⟩
  rw [Function.iterate_one, step_eq s hs]
  have : (tp L S).head = S.headD none := rfl
  rw [this, hd]
  cases L <;> rfl

lemma live_skip {j : ℕ} (c : Fin (j + 1)) : Live (.skip c : St j) := by
  simp [Live]

lemma skip_bits {j : ℕ} (c : Fin (j + 1)) (u : List Bool) :
    ∀ (L S : List Sym), ∃ L', Reach j u.length (.skip c) L
      (u.map (fun b => (some (some b) : Sym)) ++ S) (.skip c) L' S := by
  induction u with
  | nil => intro L S; exact ⟨L, Reach.refl _ _ _ _⟩
  | cons b u ih =>
    intro L S
    obtain ⟨L', h⟩ := ih (some (some b) :: L) S
    refine ⟨L', ?_⟩
    have h1 := one_right (j := j) (.skip c) (.skip c) (live_skip c) L
      ((b :: u).map (fun b => (some (some b) : Sym)) ++ S) (some (some b)) rfl
    have := h1.trans h
    rwa [Nat.add_comm] at this

def enc (u : List Bool) : List Sym := u.map (fun b => some (some b))

/-- Components followed each by a separator. -/
def comps (l : List (List Bool)) : List Sym := l.flatMap (fun u => enc u ++ [some none])

lemma comps_length_cons (u : List Bool) (l : List (List Bool)) :
    (comps (u :: l)).length = u.length + 1 + (comps l).length := by
  simp [comps, enc]
  omega

lemma skip_all {j : ℕ} (l : List (List Bool)) :
    ∀ (c : Fin (j + 1)), c.val + 1 = l.length → ∀ (L S : List Sym),
      ∃ L', Reach j (comps l).length (.skip c) L (comps l ++ S) .coin L' S := by
  induction l with
  | nil => intro c hc; simp at hc
  | cons u l ih =>
    intro c hc L S
    have e : comps (u :: l) ++ S = enc u ++ (some none :: (comps l ++ S)) := by
      simp [comps]
    obtain ⟨L1, h1⟩ := skip_bits c u L (some none :: (comps l ++ S))
    by_cases h0 : c.val = 0
    · have hl : l = [] := by
        rw [List.length_cons, h0] at hc
        exact List.length_eq_zero_iff.1 (by omega)
      subst hl
      have h2 := one_right (j := j) (.skip c) .coin (live_skip c) L1
        (some none :: (comps [] ++ S)) (some none) (by simp [delta, h0])
      refine ⟨some none :: L1, ?_⟩
      have := h1.trans h2
      rw [comps_length_cons, e]
      exact this
    · have h2 := one_right (j := j) (.skip c) (.skip ⟨c.val - 1, by omega⟩) (live_skip c) L1
        (some none :: (comps l ++ S)) (some none) (by simp [delta, h0])
      obtain ⟨L2, h3⟩ := ih ⟨c.val - 1, by omega⟩ (by
        simp only [List.length_cons] at hc
        show c.val - 1 + 1 = l.length
        omega) (some none :: L1) S
      refine ⟨L2, ?_⟩
      have := (h1.trans h2).trans h3
      rw [comps_length_cons, e]
      exact this

/-- Writing the output backwards. -/
lemma write_all {j : ℕ} (o : Fin 5) (t : Sym) (S : List Sym) :
    ∀ (k : ℕ) (hk : k ≤ (outList o).length) (L : List Sym), ∃ L' h,
      Reach j k (.write o 0) L.tail (L.headD none :: t :: S) (.write o ⟨k, by
          have := outList_len o; omega⟩) L'
        (h :: (enc ((outList o).drop ((outList o).length - k)) ++ t :: S)) := by
  intro k
  induction k with
  | zero =>
    intro hk L
    refine ⟨L.tail, L.headD none, ?_⟩
    simp only [Nat.sub_zero, List.drop_length, enc, List.map_nil, List.nil_append]
    exact Reach.refl _ _ _ _
  | succ k ih =>
    intro hk L
    obtain ⟨L', h, r⟩ := ih (by omega) L
    have hlt : k < (outList o).length := by omega
    have hlive : Live (.write o ⟨k, by have := outList_len o; omega⟩ : St j) := by simp [Live]
    have h2 := one_left (j := j) _ (.write o ⟨k + 1, by have := outList_len o; omega⟩) hlive L'
      (h :: (enc ((outList o).drop ((outList o).length - k)) ++ t :: S))
      (some (some ((outList o).reverse.getD k false))) (by
        simp only [delta, dif_pos hlt])
    refine ⟨L'.tail, L'.headD none, ?_⟩
    have e : some (some ((outList o).reverse.getD k false)) ::
        (enc ((outList o).drop ((outList o).length - k)) ++ t :: S) =
        enc ((outList o).drop ((outList o).length - (k + 1))) ++ t :: S := by
      have hi : (outList o).length - (k + 1) < (outList o).length := by omega
      rw [List.drop_eq_getElem_cons hi]
      have e1 : (outList o).length - (k + 1) + 1 = (outList o).length - k := by omega
      have e2 : (outList o).reverse.getD k false = (outList o)[(outList o).length - (k + 1)] := by
        rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_reverse]
        congr 1
        omega
      rw [e1, e2]
      rfl
    have := r.trans h2
    simp only [List.tail_cons] at this
    rw [e] at this
    exact this

lemma bits_enc (o : List Bool) (S : List Sym) (L : List Sym) :
    (tp L (enc o ++ some none :: S)).bits (Function.Embedding.refl (Option Bool)) = o := by
  have h : (tp L (enc o ++ some none :: S)).head :: (tp L (enc o ++ some none :: S)).right =
      enc o ++ some none :: S := by
    cases o <;> rfl
  unfold Tape.bits
  rw [h]
  have : (enc o ++ some none :: S).takeWhile
      (fun s => decide (s = some ((Function.Embedding.refl (Option Bool)) (some true)) ∨
        s = some ((Function.Embedding.refl (Option Bool)) (some false)))) = enc o := by
    rw [List.takeWhile_append_of_pos]
    · simp
    · intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
      cases b <;> simp
  rw [this]
  simp only [enc, List.map_map]
  conv_rhs => rw [← List.map_id o]
  refine List.map_congr_left (fun b _ => ?_)
  cases b <;> simp

/-- From the coin onwards: at most twelve steps to the accepting state with the right output. -/
lemma finish {j : ℕ} (ρ t : List Bool) (hρ : ρ.length ≤ 1) (L : List Sym) :
    ∃ n ≤ 12, ∃ L' S', Reach j n .coin L (enc ρ ++ some none :: enc t) .acc L' S' ∧
      (tp L' S').bits (Function.Embedding.refl (Option Bool)) =
        outList (kind ρ.head? t.isEmpty) := by
  -- reach the third component
  have to3 : ∃ n ≤ 2, ∃ L3, Reach j n .coin L (enc ρ ++ some none :: enc t)
      (.third ρ.head?) L3 (enc t) := by
    match ρ, hρ with
    | [], _ =>
      refine ⟨1, by omega, _, one_right (j := j) .coin (.third none) (by simp [Live]) L
        (enc [] ++ some none :: enc t) (some none) rfl⟩
    | [b], _ =>
      have h1 := one_right (j := j) .coin (.sep b) (by simp [Live]) L
        (enc [b] ++ some none :: enc t) (some (some b)) rfl
      have h2 := one_right (j := j) (.sep b) (.third (some b)) (by simp [Live])
        (some (some b) :: L) (some none :: enc t) (some none) rfl
      exact ⟨2, le_rfl, _, h1.trans h2⟩
  obtain ⟨n, hn, L3, h3⟩ := to3
  set o := kind ρ.head? t.isEmpty with ho
  have hemp : decide ((enc t).headD none = none) = t.isEmpty := by
    cases t <;> simp [enc]
  have h4 := one_left (j := j) (.third ρ.head?) (.write o 0) (by simp [Live]) L3 (enc t)
    (some none) (by simp only [delta, hemp, ho])
  obtain ⟨L5, h, h5⟩ := write_all (j := j) o (some none) (enc t).tail (outList o).length le_rfl L3
  rw [Nat.sub_self, List.drop_zero] at h5
  have hlive : Live (.write o ⟨(outList o).length, by have := outList_len o; omega⟩ : St j) := by
    simp [Live]
  have h6 := one_right (j := j) _ .acc hlive L5 (h :: (enc (outList o) ++ some none :: (enc t).tail))
    h (by simp [delta])
  refine ⟨n + 1 + (outList o).length + 1, ?_, _, _, ((h3.trans h4).trans h5).trans h6, ?_⟩
  · have := outList_len o; omega
  · exact bits_enc _ _ _

lemma tupleEnc_comps (l : List (List Bool)) (ρ t : List Bool) :
    (tupleEnc (l ++ [ρ, t])).map (fun s => (some s : Sym)) = comps l ++ (enc ρ ++ some none :: enc t) := by
  have key : ∀ (l : List (List Bool)), tupleEnc (l ++ [ρ, t]) =
      l.flatMap (fun u => u.map some ++ [none]) ++ (ρ.map some ++ none :: t.map some) := by
    intro l
    induction l with
    | nil => simp [tupleEnc, List.intercalate, List.intersperse]
    | cons u l ih =>
      have : tupleEnc (u :: (l ++ [ρ, t])) = u.map some ++ [none] ++ tupleEnc (l ++ [ρ, t]) := by
        unfold tupleEnc
        cases l <;> simp [List.intercalate, List.intersperse]
      rw [List.cons_append, this, ih]
      simp
  rw [key]
  simp [comps, enc, List.map_flatMap, List.map_append, Function.comp_def]

lemma runs (l : List (List Bool)) (j : ℕ) (hj : 0 < j) (hl : l.length = j) (ρ t : List Bool)
    (hρ : ρ.length ≤ 1) (T : ℕ) (hT : (comps l).length + 12 ≤ T) :
    RunsWithin (mach j) (l ++ [ρ, t]) (outList (kind ρ.head? t.isEmpty)) T := by
  have hq : (mach j).q₀ = (.skip ⟨j - 1, by omega⟩ : St j) := by
    show (if h : 0 < j then _ else _) = _
    rw [dif_pos hj]
  have hinit : (mach j).init (tupleEnc (l ++ [ρ, t])) =
      ⟨(.skip ⟨j - 1, by omega⟩ : St j), tp [] (comps l ++ (enc ρ ++ some none :: enc t)),
        ⟨[], none, []⟩⟩ := by
    unfold OracleTM.init
    rw [hq]
    have : (tupleEnc (l ++ [ρ, t])).map (fun s => some ((mach j).ι s)) =
        comps l ++ (enc ρ ++ some none :: enc t) := tupleEnc_comps l ρ t
    rw [this]
    rfl
  obtain ⟨L1, h1⟩ := skip_all (j := j) l ⟨j - 1, by omega⟩ (by
    show j - 1 + 1 = l.length
    omega) [] (enc ρ ++ some none :: enc t)
  obtain ⟨n, hn, L', S', h2, hb⟩ := finish (j := j) ρ t hρ L1
  obtain ⟨Q', hrun⟩ := (h1.trans h2) ⟨[], none, []⟩
  have hfix : ∀ k, (comps l).length + n ≤ k →
      ((mach j).step ∅)^[k] ((mach j).init (tupleEnc (l ++ [ρ, t]))) =
        ⟨(.acc : St j), tp L' S', Q'⟩ := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm, Function.iterate_add_apply, hinit, hrun]
    refine Function.iterate_fixed ?_ d
    unfold OracleTM.step
    exact if_pos (Or.inl rfl)
  have := hfix T (by omega)
  unfold RunsWithin OracleTM.HaltsWithin OracleTM.run
  rw [this]
  exact ⟨Or.inl rfl, hb⟩

end Dev.Advice

open Dev.Advice

/-- **Every promise problem is in `AM`** in the published model, with one coin. -/
theorem inAM_any {I : Type} (enc : I → List (List Bool)) (yes no : Set I)
    (hdis : ∀ i ∈ no, i ∉ yes) (j : ℕ) (hj : 0 < j) (henc : ∀ i, (enc i).length = j)
    (T ℓP ℓV r : I → ℕ) (hr : ∀ i, 1 ≤ r i) (hV : ∀ i, 1 ≤ ℓV i) (C : ℕ)
    (hT : ∀ i, (comps (enc i)).length + 12 ≤ C * (T i + 1)) :
    InAM enc yes no 1 T ℓP ℓV r (fun _ => 1 / 3) (fun _ => 1 / 3) := by
  classical
  set V : IPVerifier I :=
    { coins := fun i => if i ∈ yes then 1 else 0
      msg := fun _ ρ _ => bits ρ
      dec := fun _ ρ _ => !(bits ρ).isEmpty } with hVd
  have hc : ∀ i, V.coins i ≤ 1 := by
    intro i
    show (if i ∈ yes then 1 else 0) ≤ 1
    split_ifs <;> omega
  have hlen : ∀ i (ρ : Fin (V.coins i) → Bool), (bits ρ).length ≤ 1 := by
    intro i ρ
    rw [bits, List.length_ofFn]
    exact hc i
  have hacc : ∀ (i : I) (P : List (List Bool) → List Bool),
      V.accProb i 1 (ℓP i) P = coinAvg (V.coins i) (fun ρ =>
        if (!(bits ρ).isEmpty) = true ∧ (P [bits ρ]).length + 0 ≤ ℓP i then 1 else 0) := by
    intro i P
    rfl
  have hbits : ∀ i (ρ : Fin (V.coins i) → Bool), (bits ρ).length = V.coins i := by
    intro i ρ
    rw [bits, List.length_ofFn]
  have hyesc : ∀ i ∈ yes, V.coins i = 1 := fun i hi => by
    show (if i ∈ yes then 1 else 0) = 1
    rw [if_pos hi]
  have hnoc : ∀ i ∈ no, V.coins i = 0 := fun i hi => by
    show (if i ∈ yes then 1 else 0) = 0
    rw [if_neg (hdis i hi)]
  refine ⟨V, ⟨fun i _ => V.coins i, fun i => ⟨by simp, ?_⟩⟩, ⟨C, mach j, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro ρ pms hp
    have : pms = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    show bits ρ = ((bits ρ).drop (∑ j ∈ Finset.range 0, V.coins i)).take (V.coins i)
    rw [Finset.sum_range_zero, List.drop_zero, List.take_of_length_le (hbits i ρ).le]
  · intro i ρ pms hp
    have key := runs (enc i) j hj (henc i) (bits ρ) (QAdvFew.PoQOracle.tup pms) (hlen i ρ)
      (C * (T i + 1)) (hT i)
    have e : (if pms.length < 1 then QAdvFew.PoQOracle.tup [[false], V.msg i ρ pms]
        else QAdvFew.PoQOracle.tup [[true], [V.dec i ρ pms]]) =
        outList (kind (bits ρ).head? (QAdvFew.PoQOracle.tup pms).isEmpty) := by
      show (if pms.length < 1 then QAdvFew.PoQOracle.tup [[false], bits ρ]
        else QAdvFew.PoQOracle.tup [[true], [!(bits ρ).isEmpty]]) = _
      have h1 := hlen i ρ
      generalize bits ρ = u at h1 ⊢
      match pms, hp with
      | [], _ =>
        match u, h1 with
        | [], _ => rfl
        | [b], _ => cases b <;> rfl
      | [p], _ =>
        have : (QAdvFew.PoQOracle.tup [p]).isEmpty = false := by
          simp [QAdvFew.PoQOracle.tup]
        rw [this, if_neg (by simp)]
        match u, h1 with
        | [], _ => rfl
        | [b], _ => cases b <;> rfl
    rw [e]
    exact key
  · intro i
    exact le_trans (hc i) (hr i)
  · intro i ρ pms hp
    have : (List.range 1) = [0] := rfl
    rw [this]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact le_trans (hlen i ρ) (hV i)
  · intro i hi
    refine ⟨fun _ => [], ?_⟩
    rw [hacc]
    have : ∀ ρ : Fin (V.coins i) → Bool,
        (if (!(bits ρ).isEmpty) = true ∧ ([] : List Bool).length + 0 ≤ ℓP i then (1 : ℝ) else 0) = 1 := by
      intro ρ
      rw [if_pos]
      refine ⟨?_, by simp⟩
      have : (bits ρ).length = 1 := by rw [hbits, hyesc i hi]
      cases h : bits ρ with
      | nil => rw [h] at this; simp at this
      | cons a t => rfl
    simp only [this]
    simp [coinAvg]

  · intro i hi P
    rw [hacc]
    have : ∀ ρ : Fin (V.coins i) → Bool,
        (if (!(bits ρ).isEmpty) = true ∧ (P [bits ρ]).length + 0 ≤ ℓP i then (1 : ℝ) else 0) = 0 := by
      intro ρ
      rw [if_neg]
      have : bits ρ = [] := List.length_eq_zero_iff.1 (by rw [hbits, hnoc i hi])
      simp [this]
    simp only [this]
    simp [coinAvg]

lemma gates_length (b : ℕ) (g : KarpLiptonOM.Gate) :
    (KarpLiptonOM.gateCode b g).length = 3 + 2 * b := by
  cases g <;> simp [KarpLiptonOM.gateCode, KarpLiptonOM.binW] <;> omega

lemma circuit_length (n s : ℕ) (C : KarpLiptonOM.Circuit n) (h : C.gates.length = s) :
    (KarpLiptonOM.circuitCode n s C).length = s * (3 + 2 * Nat.size (n + s)) := by
  unfold KarpLiptonOM.circuitCode
  rw [h, Nat.sub_self, Nat.zero_mul, List.replicate_zero, List.append_nil, List.length_flatten,
    List.map_map]
  have : (List.length ∘ KarpLiptonOM.gateCode (Nat.size (n + s))) =
      fun _ => 3 + 2 * Nat.size (n + s) := funext (gates_length _)
  rw [this, List.map_const', List.sum_replicate, h, smul_eq_mul]

theorem chk_theorem_3_2 : ∃ p : Polynomial ℕ,
    LaconicBarrier.InAM NmCAPPInst.enc nmCAPPYes nmCAPPNo 1
      (fun I => (I.k + 1) ^ 2 * p.eval (I.n + I.w + I.C.gates.length + Nat.size I.β))
      (fun I => (I.k + 1) ^ 2 * p.eval (I.n + I.w + I.C.gates.length + Nat.size I.β))
      (fun I => (I.k + 1) ^ 2 * p.eval (I.n + I.w + I.C.gates.length + Nat.size I.β))
      (fun I => (I.k + 1) ^ 2 * p.eval (I.n + I.w + I.C.gates.length + Nat.size I.β))
      (fun _ => 1 / 3) (fun _ => 1 / 3) := by
  refine ⟨Polynomial.C 5 * (Polynomial.X + 1) ^ 2, ?_⟩
  have hpos : ∀ I : NmCAPPInst, 1 ≤ (I.k + 1) ^ 2 *
      (Polynomial.C 5 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval
        (I.n + I.w + I.C.gates.length + Nat.size I.β) := by
    intro I
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.mul_pos (pow_pos (Nat.succ_pos _) _)
      (Nat.mul_pos (by omega) (pow_pos (Nat.succ_pos _) _))
  refine inAM_any NmCAPPInst.enc nmCAPPYes nmCAPPNo ?_ 5 (by omega) (fun _ => rfl) _ _ _ _
    hpos hpos 40 ?_
  · intro I hno hyes
    have h1 := hno.2.2.2
    have h2 := hyes.2.2.2
    have hb : (I.β : ℝ) / 2 ^ I.n ≤ (1 + 1 / (I.k : ℝ)) * I.β / 2 ^ I.n := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : (0 : ℝ) ≤ 1 / (I.k : ℝ) := by positivity
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
    linarith
  · intro I
    have hlen : (Dev.Advice.comps (NmCAPPInst.enc I)).length =
        I.n + I.w + I.C.gates.length * (3 + 2 * Nat.size (I.n + I.w + I.C.gates.length)) +
          Nat.size I.β + I.k + 5 := by
      simp only [NmCAPPInst.enc, Dev.Advice.comps, Dev.Advice.enc, List.flatMap_cons,
        List.flatMap_nil, List.length_append, List.length_map, List.length_cons, List.length_nil,
        circuit_length _ _ I.C rfl, LaconicBarrier.unary, KarpLiptonOM.binW, List.length_ofFn,
        List.length_replicate]
      omega
    rw [hlen]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    set s := I.n + I.w + I.C.gates.length + Nat.size I.β with hs
    set g := I.C.gates.length with hg
    have h1 : Nat.size (I.n + I.w + g) ≤ s := le_trans
      (Nat.size_le.2 Nat.lt_two_pow_self) (by omega)
    have h2 : g * (3 + 2 * Nat.size (I.n + I.w + g)) ≤ s * (3 + 2 * s) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : I.k ≤ (I.k + 1) ^ 2 := by nlinarith
    set A := (I.k + 1) ^ 2 with hA
    have h4 : 1 ≤ A := pow_pos (Nat.succ_pos _) _
    have h5 : (s + 1) ^ 2 ≤ A * (5 * (s + 1) ^ 2) := by
      calc (s + 1) ^ 2 ≤ 1 * (5 * (s + 1) ^ 2) := by omega
        _ ≤ _ := Nat.mul_le_mul h4 le_rfl
    have h6 : A ≤ A * (5 * (s + 1) ^ 2) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have h7 : I.n + I.w + Nat.size I.β ≤ s := by omega
    nlinarith

end NearOptOWF
end

theorem solution : type_of% @NearOptOWF.chk_theorem_3_2 := @NearOptOWF.chk_theorem_3_2

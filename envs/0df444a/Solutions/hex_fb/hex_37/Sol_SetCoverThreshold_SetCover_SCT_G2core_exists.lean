-- Prove2me | solution 1 for SetCoverThreshold.SetCover.SCT.G2core_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:01.043739+00:00
-- url     : https://prove2.me/submissions/06f9b98f-44ae-4af4-ae60-56ae60651aaf

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain

/-! Spec-level part of `G2core_exists`: encode formula, capped enumerations, equalities. -/

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT.P_INST

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-! ### The encode formula -/

theorem ofFn_get_map {α β : Type} (l : List α) (g : α → β) :
    List.ofFn (fun i : Fin l.length => g (l.get i)) = l.map g := by
  apply List.ext_getElem <;> simp

theorem encOB_append (a b : List (Option Bool)) : encOB (a ++ b) = encOB a ++ encOB b := by
  simp [encOB, List.flatMap_append]

theorem encOB_cons_none (l : List (Option Bool)) : encOB (none :: l) = false :: encOB l := rfl

theorem encOB_flatMap {α : Type} (l : List α) (f : α → List (Option Bool)) :
    encOB (l.flatMap f) = l.flatMap (fun a => encOB (f a)) := by
  simp [encOB, List.flatMap_assoc]

theorem encOB_map_some {α : Type} (l : List α) (f : α → Bool) :
    encOB (l.map fun a => some (f a)) = l.flatMap (fun a => [true, f a]) := by
  simp [encOB, List.flatMap_map]

theorem encOB_encode_mk {α σ : Type} (l : List α) (S : List σ) (m : α → σ → Bool) :
    encOB (SCInstance.encode ⟨l.length, S.map fun s =>
      Finset.univ.filter fun i : Fin l.length => m (l.get i) s = true⟩) =
      l.flatMap (fun _ => [true, true]) ++ false ::
        S.flatMap (fun s => l.flatMap (fun pt => [true, m pt s]) ++ [false]) := by
  unfold SCInstance.encode
  rw [encOB_append, encOB_cons_none, encOB_flatMap]
  congr 1
  · show encOB (List.replicate l.length (some true)) = _
    rw [← List.map_const', encOB_map_some (f := fun _ => true)]
  · congr 1
    rw [List.flatMap_map]
    apply flatMap_congr'
    intro s _
    rw [encOB_append]
    have : (List.ofFn fun x : Fin l.length =>
        some (decide (x ∈ Finset.univ.filter fun i : Fin l.length => m (l.get i) s = true))) =
        l.map (fun pt => some (m pt s)) := by
      rw [← ofFn_get_map]
      congr 1
      funext x
      simp
    rw [this, encOB_map_some]
    rfl

theorem encode_rawInst (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) (code : ℕ → ℕ → Bool)
    (T : List (List ℕ)) (m' : ℕ) :
    encOB (rawInst cl ℓ k code T m').encode =
      (rawPts cl ℓ m').flatMap (fun _ => [true, true]) ++ false ::
        (setList cl ℓ k code).flatMap (fun s =>
          (rawPts cl ℓ m').flatMap (fun pt => [true, memRaw cl code T pt s]) ++ [false]) :=
  encOB_encode_mk (rawPts cl ℓ m') (setList cl ℓ k code) (memRaw cl code T)

/-! ### Forward (append) enumerations -/

def extStep {β : Type} (opts : List β) (acc : List (List β)) : List (List β) :=
  acc.flatMap fun r => opts.map fun o => r ++ [o]

def specFold {β : Type} (opts : ℕ → List β) (L : ℕ) : List (List β) :=
  (List.range L).foldl (fun acc j => extStep (opts j) acc) [[]]

def capFold {β : Type} (cap : ℕ) (opts : ℕ → List β) (L : ℕ) : List (List β) :=
  (List.range L).foldl (fun acc j => (extStep (opts j) acc).take cap) [[]]

theorem specFold_succ {β : Type} (opts : ℕ → List β) (L : ℕ) :
    specFold opts (L + 1) = extStep (opts L) (specFold opts L) := by
  simp [specFold, List.range_succ, List.foldl_append]

theorem capFold_succ {β : Type} (cap : ℕ) (opts : ℕ → List β) (L : ℕ) :
    capFold cap opts (L + 1) = (extStep (opts L) (capFold cap opts L)).take cap := by
  simp [capFold, List.range_succ, List.foldl_append]

theorem rsList_eq (M L : ℕ) : rsList M L = specFold (fun _ => cpPairs M) L := by
  induction L with
  | zero => rfl
  | succ L ih => rw [specFold_succ, ← ih]; rfl

theorem qList_eq (M nv : ℕ) (code : ℕ → ℕ → Bool) (i L : ℕ) :
    qList M nv code i L = specFold (qOpts M nv code i) L := by
  induction L with
  | zero => rfl
  | succ L ih => rw [specFold_succ, ← ih]; rfl

theorem length_extStep {β : Type} (opts : List β) (acc : List (List β)) :
    (extStep opts acc).length = acc.length * opts.length := by
  induction acc with
  | nil => simp [extStep]
  | cons r acc ih =>
    simp only [extStep, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons]; ring

theorem length_specFold_le {β : Type} (opts : ℕ → List β) (B : ℕ) (h : ∀ j, (opts j).length ≤ B)
    (L : ℕ) : (specFold opts L).length ≤ B ^ L := by
  induction L with
  | zero => simp [specFold]
  | succ L ih =>
    rw [specFold_succ, length_extStep, pow_succ]
    exact Nat.mul_le_mul ih (h L)

theorem capFold_eq {β : Type} (cap : ℕ) (opts : ℕ → List β) (L : ℕ)
    (h : ∀ j ≤ L, (specFold opts j).length ≤ cap) : capFold cap opts L = specFold opts L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [capFold_succ, ih (fun j hj => h j (by omega)), ← specFold_succ]
    exact List.take_of_length_le (h _ le_rfl)

theorem length_of_mem_specFold {β : Type} (opts : ℕ → List β) (L : ℕ) :
    ∀ q ∈ specFold opts L, q.length = L := by
  induction L with
  | zero => intro q hq; simp [specFold] at hq; simp [hq]
  | succ L ih =>
    intro q hq
    rw [specFold_succ] at hq
    simp only [extStep, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨r, hr, o, _, rfl⟩ := hq
    simp [ih r hr]

/-! ### Backward (prepend) enumeration -/

def preStep {β : Type} (opts : List β) (acc : List (List β)) : List (List β) :=
  opts.flatMap fun b => acc.map fun a => b :: a

def specFoldR {α β : Type} (opts : α → List β) (q : List α) : List (List β) :=
  q.foldr (fun x acc => preStep (opts x) acc) [[]]

def capFoldR {α β : Type} (cap : ℕ) (opts : α → List β) (q : List α) : List (List β) :=
  q.foldr (fun x acc => (preStep (opts x) acc).take cap) [[]]

theorem aList_eq (cl : List (List (Bool × ℕ))) (q : List (Bool × ℕ)) :
    aList cl q = specFoldR (aOpts cl) q := by
  induction q with
  | nil => rfl
  | cons x q ih => simp only [aList, specFoldR, List.foldr_cons, preStep] at ih ⊢; rw [ih]

theorem length_preStep {β : Type} (opts : List β) (acc : List (List β)) :
    (preStep opts acc).length = opts.length * acc.length := by
  induction opts with
  | nil => simp [preStep]
  | cons r opts ih =>
    simp only [preStep, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons]; ring

theorem length_specFoldR_le {α β : Type} (opts : α → List β) (B : ℕ) (q : List α)
    (h : ∀ x ∈ q, (opts x).length ≤ B) : (specFoldR opts q).length ≤ B ^ q.length := by
  induction q with
  | nil => simp [specFoldR]
  | cons x q ih =>
    have h1 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h2 := h x (List.mem_cons_self ..)
    show (preStep (opts x) (specFoldR opts q)).length ≤ _
    rw [length_preStep, List.length_cons, pow_succ, mul_comm (B ^ q.length)]
    exact Nat.mul_le_mul h2 h1

theorem capFoldR_eq {α β : Type} (cap : ℕ) (opts : α → List β) (B : ℕ) (hB : 1 ≤ B) (q : List α)
    (h : ∀ x ∈ q, (opts x).length ≤ B) (hc : B ^ q.length ≤ cap) :
    capFoldR cap opts q = specFoldR opts q := by
  induction q with
  | nil => rfl
  | cons x q ih =>
    have h1 : B ^ q.length ≤ cap :=
      le_trans (Nat.pow_le_pow_right hB (by simp)) hc
    have e := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) h1
    show (preStep (opts x) (capFoldR cap opts q)).take cap = preStep (opts x) (specFoldR opts q)
    rw [e]
    apply List.take_of_length_le
    exact le_trans (length_specFoldR_le opts B (x :: q) h) hc

/-! ### Labels -/

def labelCap (c : ℕ) (bs : List Bool) : ℕ :=
  bs.foldr (fun b v => min c ((if b then 1 else 0) + 2 * v)) 0

theorem labelCap_eq (c : ℕ) (bs : List Bool) : labelCap c bs = min c (labelRaw bs) := by
  induction bs with
  | nil => simp [labelCap, labelRaw]
  | cons b bs ih =>
    simp only [labelCap, List.foldr_cons] at ih ⊢
    rw [ih, labelRaw]
    split <;> omega

theorem getD_labelCap (row : List ℕ) (bs : List Bool) :
    row.getD (labelCap row.length bs) 0 = row.getD (labelRaw bs) 0 := by
  rw [labelCap_eq]
  by_cases h : labelRaw bs ≤ row.length
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega), List.getD_eq_default _ _ le_rfl,
      List.getD_eq_default _ _ (by omega)]

def memImpl (cl : List (List (Bool × ℕ))) (code : ℕ → ℕ → Bool) (T : List (List ℕ))
    (pt : List (ℕ × ℕ) × ℕ) (s : ℕ × List (Bool × ℕ) × List (List Bool)) : Bool :=
  decide (qRaw cl code s.1 pt.1 = s.2.1) &&
    decide ((T.getD pt.2 []).getD (labelCap (T.getD pt.2 []).length (indRaw code s.1 pt.1 s.2.2)) 0
      = s.1)

theorem memImpl_eq (cl : List (List (Bool × ℕ))) (code : ℕ → ℕ → Bool) (T : List (List ℕ))
    (pt : List (ℕ × ℕ) × ℕ) (s : ℕ × List (Bool × ℕ) × List (List Bool)) :
    memImpl cl code T pt s = memRaw cl code T pt s := by
  simp only [memImpl, memRaw, getD_labelCap]

/-! ### The implementation -/

abbrev X := List (List (Bool × ℕ)) × ℕ × List (List ℕ)

section impl
variable (C t k : ℕ)

def rsCap (x : X) : List (List (ℕ × ℕ)) :=
  capFold (x.2.1 + 1) (fun _ => cpPairs x.1.length) (ell C t x.2.1)

def ptsCap (x : X) : List (List (ℕ × ℕ) × ℕ) :=
  (rsCap C t x).flatMap fun r => (List.range x.2.2.length).map fun b => (r, b)

def qCap (i : ℕ) (x : X) : List (List (Bool × ℕ)) :=
  capFold (x.2.1 + 1) (qOpts x.1.length (3 * x.1.length / 5) (hcodeRaw t) i) (ell C t x.2.1)

def aCap (x : X) (q : List (Bool × ℕ)) : List (List (List Bool)) :=
  capFoldR (x.2.1 + 1) (aOpts x.1) q

def F3 (i : ℕ) (y : X × List (Bool × ℕ) × List (List Bool)) : List Bool :=
  (ptsCap C t y.1).flatMap (fun pt => [true, memImpl y.1.1 (hcodeRaw t) y.1.2.2 pt (i, y.2.1, y.2.2)])
    ++ [false]

def F2 (i : ℕ) (z : X × List (Bool × ℕ)) : List Bool :=
  (aCap z.1 z.2).flatMap fun a => F3 C t i (z.1, z.2, a)

def F1 (i : ℕ) (x : X) : List Bool :=
  (qCap C t i x).flatMap fun q => F2 C t i (x, q)

def Gimpl (x : X) : List Bool :=
  (ptsCap C t x).flatMap (fun _ => [true, true]) ++ false :: (List.range k).flatMap fun i => F1 C t i x

end impl

theorem length_cpPairs (M : ℕ) : (cpPairs M).length = 3 * M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [cpPairs, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih]; simp; ring

theorem length_qOpts_le (M nv : ℕ) (code : ℕ → ℕ → Bool) (i j : ℕ) (h : nv ≤ M) :
    (qOpts M nv code i j).length ≤ M := by
  unfold qOpts; split <;> simp; omega

theorem length_aOpts_le (cl : List (List (Bool × ℕ))) (x : Bool × ℕ) : (aOpts cl x).length ≤ 8 := by
  obtain ⟨b, c⟩ := x
  cases b
  · simp [aOpts]
  · exact le_trans (List.length_filter_le _ _) (by decide)

theorem Gimpl_eq (C t k : ℕ) (cl : List (List (Bool × ℕ))) (p : ℕ) (T : List (List ℕ))
    (hsize : (8 * cl.length + 8) ^ ell C t p ≤ p) :
    Gimpl C t k (cl, p, T) = encOB (rawInst cl (ell C t p) k (hcodeRaw t) T T.length).encode := by
  rw [encode_rawInst]
  have hB : 1 ≤ 8 * cl.length + 8 := by omega
  have hpow : ∀ j ≤ ell C t p, (8 * cl.length + 8) ^ j ≤ p + 1 := fun j hj =>
    le_trans (Nat.pow_le_pow_right hB hj) (by omega)
  have hrs : rsCap C t (cl, p, T) = rsList cl.length (ell C t p) := by
    show capFold (p + 1) (fun _ => cpPairs cl.length) (ell C t p) = _
    rw [rsList_eq]
    apply capFold_eq
    intro j hj
    refine le_trans (length_specFold_le _ (8 * cl.length + 8) (fun _ => ?_) j) (hpow j hj)
    rw [length_cpPairs]; omega
  have hpts : ptsCap C t (cl, p, T) = rawPts cl (ell C t p) T.length := by
    simp only [ptsCap, rawPts, hrs]
  have hq : ∀ i, qCap C t i (cl, p, T) =
      qList cl.length (3 * cl.length / 5) (hcodeRaw t) i (ell C t p) := by
    intro i
    show capFold (p + 1) (qOpts cl.length (3 * cl.length / 5) (hcodeRaw t) i) (ell C t p) = _
    rw [qList_eq]
    apply capFold_eq
    intro j hj
    refine le_trans (length_specFold_le _ (8 * cl.length + 8) (fun j' => ?_) j) (hpow j hj)
    exact le_trans (length_qOpts_le _ _ _ _ _ (by omega)) (by omega)
  have ha : ∀ i, ∀ q ∈ qList cl.length (3 * cl.length / 5) (hcodeRaw t) i (ell C t p),
      aCap (cl, p, T) q = aList cl q := by
    intro i q hq'
    rw [qList_eq] at hq'
    have hlen := length_of_mem_specFold _ _ q hq'
    rw [aList_eq]
    apply capFoldR_eq _ _ (8 * cl.length + 8) hB q
      (fun x _ => le_trans (length_aOpts_le cl x) (by omega))
    rw [hlen]; exact hpow _ le_rfl
  simp only [Gimpl, hpts]
  congr 2
  simp only [setList, List.flatMap_assoc, List.flatMap_map]
  apply flatMap_congr'
  intro i _
  simp only [F1, hq i]
  apply flatMap_congr'
  intro q hq'
  simp only [F2, ha i q hq']
  apply flatMap_congr'
  intro a _
  simp only [F3, hpts, memImpl_eq]

end SetCoverThreshold.SetCover.SCT.P_INST


/-! Generic capped-fold polynomial-time lemma and basic polytime pieces. -/

set_option autoImplicit false

open Turing.MultiTapeTM

namespace SetCoverThreshold.SetCover.SCT.P_INST

abbrev encLit : Bool × ℕ ↪ List Bool := encPair encBool encUnary
abbrev encCl' : List (List (Bool × ℕ)) ↪ List Bool := encList (encList encLit)
abbrev encTab' : List (List ℕ) ↪ List Bool := encList (encList encUnary)
abbrev encX : X ↪ List Bool := encPair encCl' (encPair encUnary encTab')

section general
variable {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}

@[fun_prop] theorem listGetD_pt' {l : γ → List α} {i : γ → ℕ} (d : α)
    (hl : ComputableTidilyInPolyTime l encIn (encList encA))
    (hi : ComputableTidilyInPolyTime i encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => (l x).getD (i x) d) encIn encA := by
  have h := (ComputableTidilyInPolyTime.listGetD (encA := encA) (encL := encList encA) d).comp
    (hl.prod hi)
  exact h

@[fun_prop] theorem length_pt' {l : γ → List α}
    (hl : ComputableTidilyInPolyTime l encIn (encList encA)) :
    ComputableTidilyInPolyTime (fun x => (l x).length) encIn encUnary :=
  (ComputableTidilyInPolyTime.length_list encA).comp hl

theorem length_le_encList (enc : α ↪ List Bool) (l : List α) : l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [encList_cons, List.length_append, length_frame, List.length_cons]; omega

theorem polyBounded_unary {v : γ → ℕ} (h : ComputableTidilyInPolyTime v encIn encUnary) :
    PolyBounded (fun x => (encIn x).length) v :=
  h.polyBounded_length.mono (fun x => by simp [encUnary_apply])

end general

/-! ### The generic capped fold -/

def Inv {β : Type} (encB : β ↪ List Bool) (c S n : ℕ) (acc : List (List β)) : Prop :=
  acc.length ≤ c + 1 ∧ ∀ r ∈ acc, r.length ≤ n ∧ ∀ o ∈ r, (encB o).length ≤ S

theorem Inv_size {β : Type} (encB : β ↪ List Bool) (c S n : ℕ) (acc : List (List β))
    (h : Inv encB c S n acc) :
    (encList (encList encB) acc).length ≤ (c + 1) * (2 * (n * (2 * S + 1)) + 1) := by
  obtain ⟨h1, h2⟩ := h
  have := length_encList_le (encList encB) acc (b := n * (2 * S + 1)) (fun r hr =>
    le_trans (length_encList_le encB r (h2 r hr).2) (Nat.mul_le_mul_right _ (h2 r hr).1))
  exact le_trans this (Nat.mul_le_mul_right _ h1)

theorem Inv_mono {β : Type} (encB : β ↪ List Bool) (c S n n' : ℕ) (acc : List (List β))
    (h : Inv encB c S n acc) (hn : n ≤ n') : Inv encB c S n' acc :=
  ⟨h.1, fun r hr => ⟨le_trans (h.2 r hr).1 hn, (h.2 r hr).2⟩⟩

section foldInv
variable {γ α β : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}

theorem foldInv_pt {list : γ → List α} {cap S : γ → ℕ}
    {step : γ → List (List β) → α → List (List β)}
    (hlist : ComputableTidilyInPolyTime list encIn (encList encA))
    (hcap : ComputableTidilyInPolyTime cap encIn encUnary)
    (hS : ComputableTidilyInPolyTime S encIn encUnary)
    (hstep : ComputableTidilyInPolyTime (fun p : (γ × List (List β)) × α => step p.1.1 p.1.2 p.2)
      (encPair (encPair encIn (encList (encList encB))) encA) (encList (encList encB)))
    (hinv : ∀ x (n : ℕ) acc a, a ∈ list x → Inv encB (cap x) (S x) n acc →
      Inv encB (cap x) (S x) (n + 1) (step x acc a)) :
    ComputableTidilyInPolyTime (fun x => (list x).foldl (step x) [[]]) encIn
      (encList (encList encB)) := by
  have hc := polyBounded_unary hcap
  have hs := polyBounded_unary hS
  have hl : PolyBounded (fun x => (encIn x).length) (fun x => (list x).length) :=
    hlist.polyBounded_length.mono (fun x => length_le_encList encA (list x))
  have hB : PolyBounded (fun x => (encIn x).length)
      (fun x => (cap x + 1) * (2 * ((list x).length * (2 * S x + 1)) + 1)) :=
    (hc.add (.const 1)).mul (((PolyBounded.const 2).mul
      (hl.mul (((PolyBounded.const 2).mul hs).add (.const 1)))).add (.const 1))
  have key : ∀ x (l' : List α) (acc : List (List β)) (n : ℕ), (∀ a ∈ l', a ∈ list x) →
      Inv encB (cap x) (S x) n acc → Inv encB (cap x) (S x) (n + l'.length) (l'.foldl (step x) acc) := by
    intro x l'
    induction l' with
    | nil => intro acc n _ h; simpa using h
    | cons a l' ih =>
      intro acc n hmem h
      rw [List.foldl_cons, List.length_cons, show n + (l'.length + 1) = n + 1 + l'.length by omega]
      exact ih _ _ (fun b hb => hmem b (List.mem_cons_of_mem _ hb))
        (hinv x n acc a (hmem a (List.mem_cons_self ..)) h)
  refine ComputableTidilyInPolyTime.foldlWith (par := fun x => x) (init := fun _ => [[]])
    ComputableTidilyInPolyTime.id' hlist (ComputableTidilyInPolyTime.const _) hstep hB ?_
  intro x i hi
  have h0 : Inv encB (cap x) (S x) 0 [[]] := ⟨by simp, fun r hr => by simp at hr; simp [hr]⟩
  have := key x ((list x).take i) [[]] 0 (fun a ha => List.mem_of_mem_take ha) h0
  refine le_trans (Inv_size encB _ _ _ _ this) ?_
  apply Nat.mul_le_mul_left
  have : ((list x).take i).length ≤ (list x).length := by simp
  have := Nat.mul_le_mul_right (2 * S x + 1) this
  rw [Nat.zero_add]
  omega

end foldInv

/-! ### Step functions -/

section steps
variable {δ β : Type} {encD : δ ↪ List Bool} {encB : β ↪ List Bool}

theorem extTake_pt {opts : δ → List β} {acc : δ → List (List β)} {cap : δ → ℕ}
    (hopts : ComputableTidilyInPolyTime opts encD (encList encB))
    (hacc : ComputableTidilyInPolyTime acc encD (encList (encList encB)))
    (hcap : ComputableTidilyInPolyTime cap encD encUnary) :
    ComputableTidilyInPolyTime (fun d => (extStep (opts d) (acc d)).take (cap d)) encD
      (encList (encList encB)) := by
  unfold extStep
  fun_prop

theorem preTake_pt {opts : δ → List β} {acc : δ → List (List β)} {cap : δ → ℕ}
    (hopts : ComputableTidilyInPolyTime opts encD (encList encB))
    (hacc : ComputableTidilyInPolyTime acc encD (encList (encList encB)))
    (hcap : ComputableTidilyInPolyTime cap encD encUnary) :
    ComputableTidilyInPolyTime (fun d => (preStep (opts d) (acc d)).take (cap d)) encD
      (encList (encList encB)) := by
  unfold preStep
  fun_prop

end steps

end SetCoverThreshold.SetCover.SCT.P_INST


/-! Polynomial time of the capped enumerations. -/

set_option autoImplicit false

open Turing.MultiTapeTM

namespace SetCoverThreshold.SetCover.SCT.P_INST

section basic
variable {δ : Type} {encD : δ ↪ List Bool}

theorem hcodeRaw_mod (t i j : ℕ) : hcodeRaw t i j = hcodeRaw t i (j % 2 ^ t) := by
  unfold hcodeRaw
  congr 2
  apply List.countP_congr
  intro b hb
  rw [List.mem_range] at hb
  simp [Nat.testBit_mod_two_pow, hb]

theorem hcodeRaw_tbl (t i j : ℕ) :
    hcodeRaw t i j = ((List.range (2 ^ t)).map (hcodeRaw t i)).getD (j % 2 ^ t) false := by
  rw [hcodeRaw_mod t i j, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (Nat.mod_lt _ (by positivity))]
  rfl

theorem hcode_pt (t i : ℕ) :
    ComputableTidilyInPolyTime (fun j : ℕ => hcodeRaw t i j) encUnary encBool := by
  have e : (fun j : ℕ => hcodeRaw t i j) =
      fun j => ((List.range (2 ^ t)).map (hcodeRaw t i)).getD (j % 2 ^ t) false :=
    funext (hcodeRaw_tbl t i)
  rw [e]
  have hm : ComputableTidilyInPolyTime (fun j : ℕ => j % 2 ^ t) encUnary encUnary :=
    ComputableTidilyInPolyTime.unary_mod.comp
      (ComputableTidilyInPolyTime.id'.prod (ComputableTidilyInPolyTime.const _))
  exact listGetD_pt' (encA := encBool) false (ComputableTidilyInPolyTime.const _) hm

@[fun_prop] theorem hcode_pt' (t i : ℕ) {j : δ → ℕ}
    (hj : ComputableTidilyInPolyTime j encD encUnary) :
    ComputableTidilyInPolyTime (fun d => hcodeRaw t i (j d)) encD encBool :=
  (hcode_pt t i).comp hj

theorem litAt_pt : ComputableTidilyInPolyTime
    (fun x : List (List (Bool × ℕ)) × ℕ × ℕ => litAt x.1 x.2.1 x.2.2)
    (encPair encCl' (encPair encUnary encUnary)) encLit := by
  unfold litAt; fun_prop

@[fun_prop] theorem litAt_pt' {cl : δ → List (List (Bool × ℕ))} {c q : δ → ℕ}
    (hcl : ComputableTidilyInPolyTime cl encD encCl')
    (hc : ComputableTidilyInPolyTime c encD encUnary)
    (hq : ComputableTidilyInPolyTime q encD encUnary) :
    ComputableTidilyInPolyTime (fun d => litAt (cl d) (c d) (q d)) encD encLit :=
  litAt_pt.comp (hcl.prod (hc.prod hq))

theorem ell_pt (C t : ℕ) : ComputableTidilyInPolyTime (fun x : X => ell C t x.2.1) encX encUnary := by
  unfold ell
  have h1 : ComputableTidilyInPolyTime (fun x : X => Nat.log 2 (Nat.log 2 x.2.1)) encX encUnary :=
    ComputableTidilyInPolyTime.unary_log_two.comp (ComputableTidilyInPolyTime.unary_log_two.comp
      ((ComputableTidilyInPolyTime.fst encUnary encTab').comp
        (ComputableTidilyInPolyTime.snd encCl' (encPair encUnary encTab'))))
  have h2 := ComputableTidilyInPolyTime.unary_mul.comp
    ((ComputableTidilyInPolyTime.const (encIn := encX) (encMid := encUnary) C).prod h1)
  exact ComputableTidilyInPolyTime.unary_mul.comp
    ((ComputableTidilyInPolyTime.const (encIn := encX) (encMid := encUnary) (2 ^ t)).prod h2)

end basic

/-! ### Invariant preservation -/

theorem Inv_extTake {β : Type} (encB : β ↪ List Bool) (c S n c' : ℕ) (opts : List β)
    (acc : List (List β)) (hc : c' ≤ c + 1) (hopts : ∀ o ∈ opts, (encB o).length ≤ S)
    (h : Inv encB c S n acc) : Inv encB c S (n + 1) ((extStep opts acc).take c') := by
  refine ⟨le_trans (List.length_take_le _ _) hc, fun r' hr' => ?_⟩
  have hr'' := List.mem_of_mem_take hr'
  simp only [extStep, List.mem_flatMap, List.mem_map] at hr''
  obtain ⟨r, hr, o, ho, rfl⟩ := hr''
  refine ⟨by simp [(h.2 r hr).1], fun o' ho' => ?_⟩
  rcases List.mem_append.1 ho' with h1 | h1
  · exact (h.2 r hr).2 o' h1
  · simp at h1; rw [h1]; exact hopts o ho

theorem Inv_preTake {β : Type} (encB : β ↪ List Bool) (c S n c' : ℕ) (opts : List β)
    (acc : List (List β)) (hc : c' ≤ c + 1) (hopts : ∀ o ∈ opts, (encB o).length ≤ S)
    (h : Inv encB c S n acc) : Inv encB c S (n + 1) ((preStep opts acc).take c') := by
  refine ⟨le_trans (List.length_take_le _ _) hc, fun r' hr' => ?_⟩
  have hr'' := List.mem_of_mem_take hr'
  simp only [preStep, List.mem_flatMap, List.mem_map] at hr''
  obtain ⟨o, ho, r, hr, rfl⟩ := hr''
  refine ⟨by simp [(h.2 r hr).1], fun o' ho' => ?_⟩
  rcases List.mem_cons.1 ho' with h1 | h1
  · rw [h1]; exact hopts o ho
  · exact (h.2 r hr).2 o' h1

/-! ### rs -/

abbrev encCP : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary

theorem cpPairs_pt : ComputableTidilyInPolyTime cpPairs encUnary (encList encCP) := by
  unfold cpPairs; fun_prop

theorem cpPairs_bound (M : ℕ) : ∀ o ∈ cpPairs M, (encCP o).length ≤ 2 * M + 3 := by
  intro o ho
  simp only [cpPairs, List.mem_flatMap, List.mem_range, List.mem_map] at ho
  obtain ⟨c, hc, q, hq, rfl⟩ := ho
  simp [encUnary_apply]; omega

theorem rsCap_pt (C t : ℕ) :
    ComputableTidilyInPolyTime (rsCap C t) encX (encList (encList encCP)) := by
  have hL := ell_pt C t
  have hM : ComputableTidilyInPolyTime (fun x : X => x.1.length) encX encUnary := by fun_prop
  have hp : ComputableTidilyInPolyTime (fun x : X => x.2.1 + 1) encX encUnary := by fun_prop
  have hS : ComputableTidilyInPolyTime (fun x : X => 2 * x.1.length + 3) encX encUnary := by
    fun_prop
  have hlist : ComputableTidilyInPolyTime (fun x : X => List.range (ell C t x.2.1)) encX
      (encList encUnary) := ComputableTidilyInPolyTime.range.comp hL
  have hstep : ComputableTidilyInPolyTime
      (fun q : (X × List (List (ℕ × ℕ))) × ℕ =>
        (extStep (cpPairs q.1.1.1.length) q.1.2).take (q.1.1.2.1 + 1))
      (encPair (encPair encX (encList (encList encCP))) encUnary) (encList (encList encCP)) := by
    apply extTake_pt
    · exact cpPairs_pt.comp (by fun_prop)
    · fun_prop
    · fun_prop
  exact foldInv_pt (S := fun x : X => 2 * x.1.length + 3) (cap := fun x : X => x.2.1 + 1)
    (step := fun x acc _ => (extStep (cpPairs x.1.length) acc).take (x.2.1 + 1))
    hlist hp hS hstep
    (fun x n acc a _ h => Inv_extTake _ _ _ _ _ _ _ (by omega) (cpPairs_bound _) h)

theorem ptsCap_pt (C t : ℕ) :
    ComputableTidilyInPolyTime (ptsCap C t) encX (encList (encPair (encList encCP) encUnary)) := by
  have h := rsCap_pt C t
  unfold ptsCap
  fun_prop

/-! ### q -/

theorem qOpts_pt (t i : ℕ) : ComputableTidilyInPolyTime
    (fun q : ℕ × ℕ => qOpts q.1 (3 * q.1 / 5) (hcodeRaw t) i q.2)
    (encPair encUnary encUnary) (encList encLit) := by
  unfold qOpts
  fun_prop

theorem qOpts_bound (M i j t : ℕ) :
    ∀ o ∈ qOpts M (3 * M / 5) (hcodeRaw t) i j, (encLit o).length ≤ M + 3 := by
  intro o ho
  unfold qOpts at ho
  split at ho <;> simp only [List.mem_map, List.mem_range] at ho <;> obtain ⟨c, hc, rfl⟩ := ho <;>
    simp [encUnary_apply, encBool_apply] <;> omega

theorem qCap_pt (C t i : ℕ) :
    ComputableTidilyInPolyTime (qCap C t i) encX (encList (encList encLit)) := by
  have hL := ell_pt C t
  have hp : ComputableTidilyInPolyTime (fun x : X => x.2.1 + 1) encX encUnary := by fun_prop
  have hS : ComputableTidilyInPolyTime (fun x : X => x.1.length + 3) encX encUnary := by
    fun_prop
  have hlist : ComputableTidilyInPolyTime (fun x : X => List.range (ell C t x.2.1)) encX
      (encList encUnary) := ComputableTidilyInPolyTime.range.comp hL
  have hstep : ComputableTidilyInPolyTime
      (fun q : (X × List (List (Bool × ℕ))) × ℕ =>
        (extStep (qOpts q.1.1.1.length (3 * q.1.1.1.length / 5) (hcodeRaw t) i q.2) q.1.2).take
          (q.1.1.2.1 + 1))
      (encPair (encPair encX (encList (encList encLit))) encUnary) (encList (encList encLit)) := by
    have hg : ComputableTidilyInPolyTime
        (fun q : (X × List (List (Bool × ℕ))) × ℕ => (q.1.1.1.length, q.2))
        (encPair (encPair encX (encList (encList encLit))) encUnary) (encPair encUnary encUnary) := by
      fun_prop
    have ho := (qOpts_pt t i).comp hg
    have hacc : ComputableTidilyInPolyTime (fun q : (X × List (List (Bool × ℕ))) × ℕ => q.1.2)
        (encPair (encPair encX (encList (encList encLit))) encUnary) (encList (encList encLit)) := by
      fun_prop
    have hc : ComputableTidilyInPolyTime (fun q : (X × List (List (Bool × ℕ))) × ℕ => q.1.1.2.1 + 1)
        (encPair (encPair encX (encList (encList encLit))) encUnary) encUnary := by
      fun_prop
    exact extTake_pt ho hacc hc
  exact foldInv_pt (S := fun x : X => x.1.length + 3) (cap := fun x : X => x.2.1 + 1)
    (step := fun x acc j =>
      (extStep (qOpts x.1.length (3 * x.1.length / 5) (hcodeRaw t) i j) acc).take (x.2.1 + 1))
    hlist hp hS hstep
    (fun x n acc a _ h => Inv_extTake _ _ _ _ _ _ _ (by omega) (qOpts_bound _ _ _ _) h)

/-! ### a -/

theorem aOpts_ite (cl : List (List (Bool × ℕ))) (y : Bool × ℕ) :
    aOpts cl y = if y.1 then bits3.filter (satRaw cl y.2)
      else [[false, false, false], [true, false, false]] := by
  obtain ⟨b, c⟩ := y
  cases b <;> rfl

theorem satRaw_pt : ComputableTidilyInPolyTime
    (fun w : List (List (Bool × ℕ)) × ℕ × List Bool => satRaw w.1 w.2.1 w.2.2)
    (encPair encCl' (encPair encUnary (encList encBool))) encBool := by
  unfold satRaw
  refine ComputableTidilyInPolyTime.anyWithInput (encA := encUnary)
    (ComputableTidilyInPolyTime.const _) ?_
  fun_prop

theorem aOpts_pt : ComputableTidilyInPolyTime
    (fun w : List (List (Bool × ℕ)) × (Bool × ℕ) => aOpts w.1 w.2)
    (encPair encCl' encLit) (encList (encList encBool)) := by
  have e : (fun w : List (List (Bool × ℕ)) × (Bool × ℕ) => aOpts w.1 w.2) =
      fun w => if w.2.1 then bits3.filter (fun b => satRaw w.1 w.2.2 b)
        else [[false, false, false], [true, false, false]] := funext fun w => aOpts_ite w.1 w.2
  rw [e]
  have hs : ComputableTidilyInPolyTime
      (fun p : (List (List (Bool × ℕ)) × (Bool × ℕ)) × List Bool => satRaw p.1.1 p.1.2.2 p.2)
      (encPair (encPair encCl' encLit) (encList encBool)) encBool :=
    have hg : ComputableTidilyInPolyTime
        (fun p : (List (List (Bool × ℕ)) × (Bool × ℕ)) × List Bool => (p.1.1, p.1.2.2, p.2))
        (encPair (encPair encCl' encLit) (encList encBool))
        (encPair encCl' (encPair encUnary (encList encBool))) := by fun_prop
    satRaw_pt.comp hg
  have hf : ComputableTidilyInPolyTime
      (fun w : List (List (Bool × ℕ)) × (Bool × ℕ) => bits3.filter (fun b => satRaw w.1 w.2.2 b))
      (encPair encCl' encLit) (encList (encList encBool)) :=
    ComputableTidilyInPolyTime.filterWithInput (ComputableTidilyInPolyTime.const _) hs
  have hc : ComputableTidilyInPolyTime (fun w : List (List (Bool × ℕ)) × (Bool × ℕ) => w.2.1)
      (encPair encCl' encLit) encBool := by fun_prop
  exact ComputableTidilyInPolyTime.cond hc hf (ComputableTidilyInPolyTime.const _)

theorem aOpts_bound (cl : List (List (Bool × ℕ))) (y : Bool × ℕ) :
    ∀ o ∈ aOpts cl y, (encList encBool o).length ≤ 9 := by
  intro o ho
  have h3 : o.length = 3 := by
    obtain ⟨b, c⟩ := y
    cases b
    · simp [aOpts] at ho; rcases ho with rfl | rfl <;> rfl
    · have := List.mem_of_mem_filter ho
      simp [bits3] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have := length_encList_le encBool o (b := 1) (fun a _ => by simp [encBool_apply])
  omega

abbrev encZ : X × List (Bool × ℕ) ↪ List Bool := encPair encX (encList encLit)

theorem capFoldR_eq_foldl {α β : Type} (cap : ℕ) (opts : α → List β) (q : List α) :
    capFoldR cap opts q = q.reverse.foldl (fun acc y => (preStep (opts y) acc).take cap) [[]] := by
  rw [List.foldl_reverse]; rfl

theorem aCap_pt : ComputableTidilyInPolyTime (fun z : X × List (Bool × ℕ) => aCap z.1 z.2) encZ
    (encList (encList (encList encBool))) := by
  have e : (fun z : X × List (Bool × ℕ) => aCap z.1 z.2) = fun z =>
      z.2.reverse.foldl (fun acc y => (preStep (aOpts z.1.1 y) acc).take (z.1.2.1 + 1)) [[]] :=
    funext fun z => capFoldR_eq_foldl _ _ _
  rw [e]
  have hp : ComputableTidilyInPolyTime (fun z : X × List (Bool × ℕ) => z.1.2.1 + 1) encZ encUnary := by
    fun_prop
  have hlist : ComputableTidilyInPolyTime (fun z : X × List (Bool × ℕ) => z.2.reverse) encZ
      (encList encLit) := by fun_prop
  have hstep : ComputableTidilyInPolyTime
      (fun q : ((X × List (Bool × ℕ)) × List (List (List Bool))) × (Bool × ℕ) =>
        (preStep (aOpts q.1.1.1.1 q.2) q.1.2).take (q.1.1.1.2.1 + 1))
      (encPair (encPair encZ (encList (encList (encList encBool)))) encLit)
      (encList (encList (encList encBool))) := by
    have hg : ComputableTidilyInPolyTime
        (fun q : ((X × List (Bool × ℕ)) × List (List (List Bool))) × (Bool × ℕ) => (q.1.1.1.1, q.2))
        (encPair (encPair encZ (encList (encList (encList encBool)))) encLit)
        (encPair encCl' encLit) := by
      fun_prop
    have ho := aOpts_pt.comp hg
    have hacc : ComputableTidilyInPolyTime
        (fun q : ((X × List (Bool × ℕ)) × List (List (List Bool))) × (Bool × ℕ) => q.1.2)
        (encPair (encPair encZ (encList (encList (encList encBool)))) encLit)
        (encList (encList (encList encBool))) := by
      fun_prop
    have hc : ComputableTidilyInPolyTime
        (fun q : ((X × List (Bool × ℕ)) × List (List (List Bool))) × (Bool × ℕ) => q.1.1.1.2.1 + 1)
        (encPair (encPair encZ (encList (encList (encList encBool)))) encLit) encUnary := by
      fun_prop
    exact preTake_pt ho hacc hc
  exact foldInv_pt (S := fun _ => 9) (cap := fun z : X × List (Bool × ℕ) => z.1.2.1 + 1)
    (step := fun z acc y => (preStep (aOpts z.1.1 y) acc).take (z.1.2.1 + 1))
    hlist hp (ComputableTidilyInPolyTime.const _) hstep
    (fun x n acc a _ h => Inv_preTake _ _ _ _ _ _ _ (by omega) (aOpts_bound _ _) h)

end SetCoverThreshold.SetCover.SCT.P_INST


/-! Polynomial time of the membership test (fixed set-class index `i`). -/

set_option autoImplicit false

open Turing.MultiTapeTM

namespace SetCoverThreshold.SetCover.SCT.P_INST

theorem qRaw_eq (cl : List (List (Bool × ℕ))) (code : ℕ → ℕ → Bool) (i : ℕ) (r : List (ℕ × ℕ)) :
    qRaw cl code i r = (List.range r.length).map fun j =>
      if code i j then (true, (r.getD j (0, 0)).1)
      else (false, (litAt cl (r.getD j (0, 0)).1 (r.getD j (0, 0)).2).2) := rfl

theorem indRaw_eq (code : ℕ → ℕ → Bool) (i : ℕ) (r : List (ℕ × ℕ)) (a : List (List Bool)) :
    indRaw code i r a = (List.range r.length).map fun j =>
      if code i j then (a.getD j []).getD (r.getD j (0, 0)).2 false
      else (a.getD j []).getD 0 false := rfl

theorem qRaw_pt (t i : ℕ) : ComputableTidilyInPolyTime
    (fun w : List (List (Bool × ℕ)) × List (ℕ × ℕ) => qRaw w.1 (hcodeRaw t) i w.2)
    (encPair encCl' (encList encCP)) (encList encLit) := by
  simp only [qRaw_eq]
  refine ComputableTidilyInPolyTime.mapWithInput (encA := encUnary) (by fun_prop) ?_
  fun_prop

theorem indRaw_pt (t i : ℕ) : ComputableTidilyInPolyTime
    (fun w : List (ℕ × ℕ) × List (List Bool) => indRaw (hcodeRaw t) i w.1 w.2)
    (encPair (encList encCP) (encList (encList encBool))) (encList encBool) := by
  simp only [indRaw_eq]
  refine ComputableTidilyInPolyTime.mapWithInput (encA := encUnary) (by fun_prop) ?_
  fun_prop

def labStep (c v : ℕ) (b : Bool) : ℕ := min c ((if b then 1 else 0) + 2 * v)

theorem labelCap_eq_foldl (c : ℕ) (bs : List Bool) :
    labelCap c bs = bs.reverse.foldl (labStep c) 0 := by
  rw [List.foldl_reverse]; rfl

theorem labStep_foldl_le (c : ℕ) : ∀ (l : List Bool) (v : ℕ), v ≤ c → l.foldl (labStep c) v ≤ c := by
  intro l
  induction l with
  | nil => intro v h; simpa using h
  | cons b l ih => intro v _; exact ih _ (min_le_left _ _)

theorem labelCap_pt : ComputableTidilyInPolyTime (fun w : ℕ × List Bool => labelCap w.1 w.2)
    (encPair encUnary (encList encBool)) encUnary := by
  have e : (fun w : ℕ × List Bool => labelCap w.1 w.2) =
      fun w => w.2.reverse.foldl (labStep w.1) 0 := funext fun w => labelCap_eq_foldl _ _
  rw [e]
  have hstep : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × Bool => labStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBool) encUnary := by
    unfold labStep; fun_prop
  have hfst : ComputableTidilyInPolyTime (fun w : ℕ × List Bool => w.1)
      (encPair encUnary (encList encBool)) encUnary := by fun_prop
  refine ComputableTidilyInPolyTime.foldlWith (par := fun w : ℕ × List Bool => w.1)
    (init := fun _ => 0) (B := fun w => w.1) hfst (by fun_prop)
    (ComputableTidilyInPolyTime.const _) hstep (polyBounded_unary hfst) ?_
  intro w i _
  simpa [encUnary_apply] using labStep_foldl_le w.1 _ 0 (Nat.zero_le _)

abbrev Y := X × List (Bool × ℕ) × List (List Bool)
abbrev encY : Y ↪ List Bool := encPair encX (encPair (encList encLit) (encList (encList encBool)))
abbrev encPt : List (ℕ × ℕ) × ℕ ↪ List Bool := encPair (encList encCP) encUnary
abbrev encW : Y × (List (ℕ × ℕ) × ℕ) ↪ List Bool := encPair encY encPt

theorem mem_pt (t i : ℕ) : ComputableTidilyInPolyTime
    (fun w : Y × (List (ℕ × ℕ) × ℕ) => memImpl w.1.1.1 (hcodeRaw t) w.1.1.2.2 w.2 (i, w.1.2.1, w.1.2.2))
    encW encBool := by
  show ComputableTidilyInPolyTime (fun w : Y × (List (ℕ × ℕ) × ℕ) =>
      decide (qRaw w.1.1.1 (hcodeRaw t) i w.2.1 = w.1.2.1) &&
      decide ((w.1.1.2.2.getD w.2.2 []).getD
        (labelCap (w.1.1.2.2.getD w.2.2 []).length (indRaw (hcodeRaw t) i w.2.1 w.1.2.2)) 0 = i))
    encW encBool
  have g1 : ComputableTidilyInPolyTime (fun w : Y × (List (ℕ × ℕ) × ℕ) => (w.1.1.1, w.2.1)) encW
      (encPair encCl' (encList encCP)) := by fun_prop
  have hq := (qRaw_pt t i).comp g1
  have hq2 : ComputableTidilyInPolyTime (fun w : Y × (List (ℕ × ℕ) × ℕ) => w.1.2.1) encW
      (encList encLit) := by fun_prop
  have hA := ComputableTidilyInPolyTime.decide_eq' hq hq2
  have g2 : ComputableTidilyInPolyTime (fun w : Y × (List (ℕ × ℕ) × ℕ) => (w.2.1, w.1.2.2)) encW
      (encPair (encList encCP) (encList (encList encBool))) := by fun_prop
  have hind := (indRaw_pt t i).comp g2
  have hrow : ComputableTidilyInPolyTime (fun w : Y × (List (ℕ × ℕ) × ℕ) => w.1.1.2.2.getD w.2.2 [])
      encW (encList encUnary) := by fun_prop
  have hlen := length_pt' hrow
  have hlab := labelCap_pt.comp (hlen.prod hind)
  have hget := listGetD_pt' (encA := encUnary) 0 hrow hlab
  have hB := ComputableTidilyInPolyTime.decide_eq' hget
    (ComputableTidilyInPolyTime.const (encIn := encW) (encMid := encUnary) i)
  exact ComputableTidilyInPolyTime.bool_and' hA hB

end SetCoverThreshold.SetCover.SCT.P_INST


/-! `G2core_exists`: the instance builder on raw data is polynomial-time. -/

set_option autoImplicit false

open Turing.MultiTapeTM

namespace SetCoverThreshold.SetCover.SCT.P_INST

theorem F3_pt (C t i : ℕ) : ComputableTidilyInPolyTime (F3 C t i) encY (encList encBool) := by
  have hpts : ComputableTidilyInPolyTime (fun y : Y => ptsCap C t y.1) encY
      (encList encPt) := (ptsCap_pt C t).comp (by fun_prop)
  have hm := mem_pt t i
  have hb : ComputableTidilyInPolyTime
      (fun w : Y × (List (ℕ × ℕ) × ℕ) =>
        [true, memImpl w.1.1.1 (hcodeRaw t) w.1.1.2.2 w.2 (i, w.1.2.1, w.1.2.2)]) encW
      (encList encBool) :=
    ComputableTidilyInPolyTime.cons' (ComputableTidilyInPolyTime.const _)
      (ComputableTidilyInPolyTime.cons' hm (ComputableTidilyInPolyTime.const _))
  have hf := ComputableTidilyInPolyTime.flatMapWithInput
    (f := fun (y : Y) (pt : List (ℕ × ℕ) × ℕ) =>
      [true, memImpl y.1.1 (hcodeRaw t) y.1.2.2 pt (i, y.2.1, y.2.2)]) hpts hb
  exact ComputableTidilyInPolyTime.listAppend' hf (ComputableTidilyInPolyTime.const _)

theorem F2_pt (C t i : ℕ) : ComputableTidilyInPolyTime (F2 C t i) encZ (encList encBool) := by
  have g : ComputableTidilyInPolyTime
      (fun p : (X × List (Bool × ℕ)) × List (List Bool) => ((p.1.1, p.1.2, p.2) : Y))
      (encPair encZ (encList (encList encBool))) encY := by fun_prop
  have hb := (F3_pt C t i).comp g
  exact ComputableTidilyInPolyTime.flatMapWithInput aCap_pt hb

theorem F1_pt (C t i : ℕ) : ComputableTidilyInPolyTime (F1 C t i) encX (encList encBool) := by
  have g : ComputableTidilyInPolyTime
      (fun p : X × List (Bool × ℕ) => ((p.1, p.2) : X × List (Bool × ℕ)))
      (encPair encX (encList encLit)) encZ := by fun_prop
  have hb := (F2_pt C t i).comp g
  exact ComputableTidilyInPolyTime.flatMapWithInput (qCap_pt C t i) hb

theorem Gimpl_pt (C t k : ℕ) : ComputableTidilyInPolyTime (Gimpl C t k) encX (encList encBool) := by
  have h1 := ComputableTidilyInPolyTime.flatMapWithInput
    (f := fun (_ : X) (_ : List (ℕ × ℕ) × ℕ) => [true, true]) (ptsCap_pt C t)
    (ComputableTidilyInPolyTime.const (encIn := encPair encX encPt) (encMid := encList encBool)
      [true, true])
  have h2 : ComputableTidilyInPolyTime (fun x : X => (List.range k).flatMap fun i => F1 C t i x)
      encX (encList encBool) :=
    ComputableTidilyInPolyTime.flatMapConst (List.range k) (fun i _ => F1_pt C t i)
  have h3 := ComputableTidilyInPolyTime.cons' (ComputableTidilyInPolyTime.const false) h2
  exact ComputableTidilyInPolyTime.listAppend' h1 h3

end SetCoverThreshold.SetCover.SCT.P_INST

namespace SetCoverThreshold.SetCover.SCT

open CookPvsNP

theorem G2core_exists_pf (C t k : ℕ) :
    ∃ G : (List (List (Bool × ℕ)) × ℕ × List (List ℕ)) → List Bool,
      ComputableInPolyTime G
        (encPair (encList (encList (encPair encBool encUnary)))
          (encPair encUnary (encList (encList encUnary)))) encBits ∧
      ∀ cl p T, (8 * cl.length + 8) ^ ell C t p ≤ p →
        G (cl, p, T) = encOB (rawInst cl (ell C t p) k (hcodeRaw t) T T.length).encode := by
  refine ⟨P_INST.Gimpl C t k, ?_, fun cl p T h => P_INST.Gimpl_eq C t k cl p T h⟩
  have hb := (bits_encList_polyTime encBool).2.tidy
  exact ComputableInPolyTime.of_tidy (hb.comp (P_INST.Gimpl_pt C t k))

end SetCoverThreshold.SetCover.SCT


open CookPvsNP Turing.MultiTapeTM SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT in
theorem solution (C t k : ℕ) :
    ∃ G : (List (List (Bool × ℕ)) × ℕ × List (List ℕ)) → List Bool,
      ComputableInPolyTime G (encPair (encList (encList (encPair encBool encUnary))) (encPair encUnary (encList (encList encUnary)))) encBits ∧
      ∀ cl p T, (8 * cl.length + 8) ^ ell C t p ≤ p →
        G (cl, p, T) = encOB (rawInst cl (ell C t p) k (hcodeRaw t) T T.length).encode := by
  apply SetCoverThreshold.SetCover.SCT.G2core_exists_pf <;> assumption

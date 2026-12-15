-- Prove2me | solution 2 for MayersUSQC.projected_fictive_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:40:45.330235+00:00
-- url     : https://prove2.me/submissions/2ddeacc8-6a71-45aa-98df-a2e22ee21fde

import Mathlib
import Definitions.hex_95.hex_b9.Def_MayersUSQC_Modified
import Definitions.hex_76.hex_37.Def_MayersUSQC_Sampling
import Theorems.hex_09.hex_dd.Thm_MayersUSQC_partial_view_projection

open MayersUSQC Matrix
variable {N : ℕ}

private def tag (b : Bool) : Label := if b then .inT else .inE
private def labs (D : Finset (Fin N)) (t : Fin N → Bool) : D → Label :=
  fun i => tag (t i)
private noncomputable def wt (p : ℝ) (t : Fin N → Bool) : ℝ :=
  ∏ i, if t i then p else 1-p

private lemma push (D : Finset (Fin N)) (p : ℝ) (l : D → Label) :
    ∑ t : Fin N → Bool, (if labs D t = l then wt p t else 0) =
      labellingProb p (1-p) l := by
  let f (i : Fin N) (b : Bool) : ℝ :=
    if hi : i ∈ D then
      if tag b = l ⟨i,hi⟩ then (if b then p else 1-p) else 0
    else if b then p else 1-p
  have he (t : Fin N → Bool) :
      (if labs D t = l then wt p t else 0) = ∏ i, f i (t i) := by
    split
    · rename_i h
      subst l
      unfold wt
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ D <;> simp [f, hi, labs]
    · rename_i h
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i.val)
      change tag (t i.val) ≠ l i at hi
      simp [f, i.property, hi]
  simp_rw [he]
  rw [← Fintype.prod_sum f, ← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ D)]
  have ho (i : {j // j ∉ D}) : ∑ b, f i b = 1 := by
    simp [f, i.property]
  rw [Finset.prod_eq_one (fun i _ => ho i), mul_one]
  unfold labellingProb
  apply Finset.prod_congr (by ext; simp)
  intro i _
  simp only [f, dif_pos i.property, Fintype.sum_bool, tag]
  cases l i <;> simp [labelProb]

private lemma average (D : Finset (Fin N)) (p : ℝ) (f : (D → Label) → ℝ) :
    ∑ t : Fin N → Bool, wt p t * f (labs D t) =
      ∑ l, labellingProb p (1-p) l * f l := by
  simp_rw [← push, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (D → Label)))]
  apply Finset.sum_congr rfl
  intro t _
  simp [ite_mul]

private lemma errCount (h : Outcome N) (D : Finset (Fin N)) (hd : D ⊆ detectedSet h)
    (x : Fin N → ZMod 2) (t : Fin N → Bool) (b : Bool) :
    labelErrors (fun i : D => x i - (h i).getD 0) (labs D t) (tag b) =
      distOn (D.filter (fun i => t i = b)) x h := by
  have iff' (i : D) : (tag (t i) = tag b ∧ x i - (h i).getD 0 ≠ 0) ↔
      t i = b ∧ h i ≠ some (x i) := by
    have hn := (Finset.mem_filter.mp (hd i.property)).2
    have hi : tag (t i) = tag b ↔ t i = b := by
      cases t i <;> cases b <;> simp [tag]
    rw [hi]
    cases he : h i with
    | none => exact (hn he).elim
    | some y => simp [sub_ne_zero, ne_comm]
  unfold labelErrors distOn
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    obtain ⟨ht,he⟩ := (iff' i).mp (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨i.property,ht⟩,he⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro i hi
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hm,hb⟩ := Finset.mem_filter.mp ht
    exact ⟨⟨i,hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,(iff' ⟨i,hm⟩).mpr ⟨hb,he⟩⟩,rfl⟩

private noncomputable def testValue (P : Params) (D : Finset (Fin N)) (h : Outcome N)
    (x : Fin N → ZMod 2) (t : Fin N → Bool) (u : ℝ) : ℝ :=
  if P.nOmin ≤ D.card ∧ (distOn (D.filter (fun i => t i = true)) x h : ℝ) <
      P.δ * P.pT * D.card ∧ ¬ ((distOn (D.filter (fun i => t i = false)) x h : ℝ) <
      (P.δ + P.ε) * (1-P.pT) * D.card) then u else 0

private lemma testAverage (P : Params) (D : Finset (Fin N)) (h : Outcome N)
    (hd : D ⊆ detectedSet h) (x : Fin N → ZMod 2) (u : ℝ) :
    let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
    ∑ t, wt P.pT t * testValue P D h x t u =
      u * (if P.nOmin ≤ Fintype.card D then
        ∑ ℓ : D → Label,
          if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
            ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
          then labellingProb P.pT (1-P.pT) ℓ else 0
        else 0) := by
  intro e
  let pass := fun l : D → Label => (labelErrors e l .inT : ℝ) < P.δ * P.pT * D.card ∧
    ¬ ((labelErrors e l .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * D.card)
  let f := fun l : D → Label => if P.nOmin ≤ D.card ∧ pass l then u else 0
  have he (t : Fin N → Bool) : testValue P D h x t u = f (labs D t) := by
    unfold testValue f pass e
    rw [← errCount h D hd x t true, ← errCount h D hd x t false]
    rfl
  simp_rw [he]
  rw [average, Fintype.card_coe]
  change _ = u * (if P.nOmin ≤ D.card then
    ∑ l, if pass l then labellingProb P.pT (1-P.pT) l else 0 else 0)
  by_cases hn : P.nOmin ≤ D.card
  · rw [if_pos hn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : pass l <;> simp [f, hn, hl, mul_comm]
  · simp [f,hn]

private lemma reorder {B C H T X : Type} [Fintype B] [Fintype C] [Fintype H]
    [Fintype T] [Fintype X] (a : ℝ) (w : T → ℝ) (f : B → C → H → T → X → ℝ) :
    (∑ i : B × C × H × T, a * w i.2.2.2 * ∑ x, f i.1 i.2.1 i.2.2.1 i.2.2.2 x) =
      a * ∑ b, ∑ x, ∑ c, ∑ h, ∑ t, w t * f b c h t x := by
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset X))]
  simp_rw [Finset.mul_sum]

open Classical Matrix in
theorem solution (N : ℕ) (P : Params) (hδ : 0 < P.δ) (hpT : 0 < P.pT)
    (hpT1 : P.pT ≤ 1) (hε : 0 < P.ε) (rule : CodeRule N) {J : Type} [Fintype J]
    (A : EveBobAttack N rule J) (S : Finset (ModView N rule J))
    (hs : ∀ v ∈ S, 0 < probView (modLaw P rule A) v ∧ PT P v.1.1.toPub ∧
      P.nOmin ≤ v.1.1.toPub.nOmega) :
    (∑ v ∈ S, let q := v.1.1
              let Q := piZero q.toPub.keySet q.bt q.h (dPlus P P.ε q.toPub)
              (trace (A.M v.1 v.2 * Q * rhoCQMod P rule v * Q)).re) ≤
    ((2 : ℝ) ^ (3*N))⁻¹ * (∑ bt : Fin N → Bool, ∑ x : Fin N → ZMod 2,
      ∑ z : Fin N → Bool, ∑ h : Outcome N,
        let D := (detectedSet h).filter (fun i => z i = true)
        let e : D → ZMod 2 := fun i => x i.1 - (h i.1).getD 0
        (expectation (bb84 x bt) (A.Mh bt h)).re *
          (if P.nOmin ≤ Fintype.card D then
            ∑ ℓ : D → Label,
              if (labelErrors e ℓ .inT : ℝ) < P.δ * P.pT * Fintype.card D ∧
                 ¬ ((labelErrors e ℓ .inE : ℝ) < (P.δ + P.ε) * (1-P.pT) * Fintype.card D)
              then labellingProb P.pT (1-P.pT) ℓ else 0
           else 0)) := by
  let idx := fun v : ModView N rule J =>
    (v.1.1.bt, (fun i => decide (v.1.1.a i = flipOutside v.1.1.bt v.1.1.R i)),
      v.1.1.h, (fun i => decide (i ∈ v.1.1.R)))
  let f := fun (bt z : Fin N → Bool) (h : Outcome N) (t : Fin N → Bool) (x : Fin N → ZMod 2) =>
    testValue P ((detectedSet h).filter (fun i => z i = true)) h x t
      (expectation (bb84 x bt) (A.Mh bt h)).re
  rw [← Finset.sum_fiberwise S idx]
  refine le_trans ?_ (le_of_eq ((reorder (((2:ℝ)^(3*N))⁻¹) (wt P.pT) f).trans ?_))
  · apply Finset.sum_le_sum
    rintro ⟨bt,z,h,t⟩ _
    apply partial_view_projection N P hδ hpT hpT1 hε rule A bt z t h
    · intro v hv
      exact hs v (Finset.mem_filter.mp hv).1
    · intro v hv
      have hi := (Finset.mem_filter.mp hv).2
      simp only [idx, Prod.mk.injEq] at hi
      exact ⟨hi.1,hi.2.1,hi.2.2.2,hi.2.2.1⟩
  · congr 1
    refine Finset.sum_congr rfl fun bt _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => ?_
    exact testAverage P _ h (Finset.filter_subset _ _) x _

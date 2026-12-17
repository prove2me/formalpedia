-- Prove2me | solution 1 for BKMultiUnit.capped_revenue_suffices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:56:41.782604+00:00
-- url     : https://prove2.me/submissions/648b2c7f-5fe6-4b69-8419-056e6c30174e

import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_5f.hex_e7.Def_BKMultiUnit_revOPTWith
import Mathlib
open BKMultiUnit MeasureTheory Set
open scoped ENNReal
open Classical in
private noncomputable def success {N : ℕ} (A : Set ℝ) (v : Fin N → ℝ) : Finset (Fin N) := Finset.univ.filter fun i => v i ∈ A

private lemma success_fiber {N : ℕ} (A : Set ℝ) (S : Finset (Fin N)) :
    success A ⁻¹' {S} = univ.pi (fun i => if i ∈ S then A else Aᶜ) := by
  classical
  ext v
  simp only [mem_preimage,mem_singleton_iff,mem_univ_pi,success,Finset.ext_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor <;> intro h i <;> specialize h i <;> by_cases hi : i ∈ S <;> simpa [hi] using h

private lemma meas_fiber {N : ℕ} {A : Set ℝ} (hA : MeasurableSet A) (S : Finset (Fin N)) :
    MeasurableSet (success A ⁻¹' {S}) := by
  rw [success_fiber]
  exact MeasurableSet.univ_pi fun i => by split <;> simp_all

private lemma kth_finite {N : ℕ} (k : ℕ) (v : Fin N → ℝ) : kthHighest k v ≠ ⊤ := by
  unfold kthHighest
  exact Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞) < ⊤) |>.mpr (fun _ _ => ENNReal.ofReal_lt_top) |>.ne

private lemma kth_ge_iff {N : ℕ} {k : ℕ} (hk : 0 < k) (v : Fin N → ℝ) {x : ℝ} (hx : 0 < x) :
    x ≤ (kthHighest k v).toReal ↔ k ≤ (success (Ici x) v).card := by
  classical
  rw [← ENNReal.ofReal_le_iff_le_toReal (kth_finite k v),kthHighest,Finset.le_sup_iff (ENNReal.ofReal_pos.mpr hx)]
  constructor
  · rintro ⟨i,hi,hh⟩
    have hv : x ≤ v i := (ENNReal.ofReal_le_ofReal_iff'.mp hh).resolve_right hx.not_ge
    refine (Finset.mem_filter.mp hi).2.trans (Finset.card_le_card ?_)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.trans (Finset.mem_filter.mp hj).2⟩
  · intro H
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (success (Ici x) v) v
      (Finset.card_pos.mp (hk.trans_le H))
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.trans (Finset.card_le_card ?_)⟩,?_⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmin j hj⟩
    · exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp hi).2

private lemma kth_meas {N k : ℕ} (hk : 0 < k) : Measurable (fun v : Fin N → ℝ => (kthHighest k v).toReal) := by
  classical
  apply measurable_of_Ici
  intro x
  by_cases hx : 0 < x
  · have he : (fun v : Fin N → ℝ => (kthHighest k v).toReal) ⁻¹' Ici x =
        ⋃ s ∈ (Finset.univ.filter fun s : Finset (Fin N) => k ≤ s.card), success (Ici x) ⁻¹' {s} := by
      ext v
      simp [kth_ge_iff hk v hx]
    rw [he]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun s _ => meas_fiber measurableSet_Ici s)
  · have : (fun v : Fin N → ℝ => (kthHighest k v).toReal) ⁻¹' Ici x = univ :=
      eq_univ_iff_forall.mpr fun _ => (le_of_not_gt hx).trans ENNReal.toReal_nonneg
    rw [this]; exact MeasurableSet.univ


private lemma more_buyers (m : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ≥0∞ → ℝ≥0∞) (hf : Measurable f) (hmono : Monotone f) :
    Monotone (fun N : ℕ => ∫⁻ v, f (kthHighest (m+1) v) ∂Measure.pi (fun _ : Fin N => μ)) := by
  classical
  apply monotone_nat_of_le_succ
  intro N
  let i := Fin.last N
  let π (v : Fin (N+1) → ℝ) (j : Fin N) := v (i.succAbove j)
  have hπ : MeasurePreserving π (Measure.pi fun _ : Fin (N+1) => μ) (Measure.pi fun _ : Fin N => μ) :=
    (measurePreserving_snd (μ := μ) (ν := Measure.pi fun _ : Fin N => μ)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => μ) i)
  have hmeas : Measurable fun v : Fin N → ℝ => f (kthHighest (m+1) v) := by
    have H := ENNReal.measurable_ofReal.comp (kth_meas (N := N) (Nat.succ_pos m))
    have H' : Measurable fun v : Fin N → ℝ => kthHighest (m+1) v := by
      simpa only [Function.comp_def,ENNReal.ofReal_toReal (kth_finite _ _)] using H
    exact hf.comp H'
  change (∫⁻ v, f (kthHighest (m+1) v) ∂Measure.pi (fun _ : Fin N => μ)) ≤ _
  rw [← hπ.lintegral_comp hmeas]
  apply lintegral_mono
  intro v
  apply hmono
  change kthHighest (m+1) (π v) ≤ kthHighest (m+1) v
  unfold kthHighest
  apply Finset.sup_le
  intro j hj
  apply Finset.le_sup (f := fun k => ENNReal.ofReal (v k)) (b := i.succAbove j)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans ?_⟩
  apply Finset.card_le_card_of_injOn i.succAbove
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩
  · exact i.succAbove_right_injective.injOn

private lemma meas_rank {n : ℕ} (m : ℕ) : Measurable fun v : Fin n → ℝ => kthHighest (m+1) v := by
  have H := ENNReal.measurable_ofReal.comp (kth_meas (N := n) (Nat.succ_pos m))
  simpa only [Function.comp_def,ENNReal.ofReal_toReal (kth_finite _ _)] using H

private lemma rank_antitone {N : ℕ} {s m : ℕ} (h : s ≤ m) (v : Fin N → ℝ) :
    kthHighest (m+1) v ≤ kthHighest (s+1) v := by
  classical
  unfold kthHighest
  apply Finset.sup_mono
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Nat.succ_le_succ h).trans (Finset.mem_filter.mp hj).2⟩

open Classical in
private lemma opt_split (m n : ℕ) (μ : Measure ℝ) (r : ℝ) :
    revOPTWith m n μ r =
      ENNReal.ofReal r * (∫⁻ v, ((min m (success (Ici r) v).card : ℕ):ℝ≥0∞) ∂Measure.pi (fun _ : Fin n => μ)) +
      m * (∫⁻ v, kthHighest (m+1) v - ENNReal.ofReal r ∂Measure.pi (fun _ : Fin n => μ)) := by
  let a := ENNReal.ofReal r
  have eqn (v : Fin n → ℝ) :
      ((min m (success (Ici r) v).card:ℕ):ℝ≥0∞)*max a (kthHighest (m+1) v) =
      ((m:ℝ≥0∞)*(kthHighest (m+1) v-a)) + a*((min m (success (Ici r) v).card:ℕ):ℝ≥0∞) := by
    let z := kthHighest (m+1) v
    by_cases h : z ≤ a
    · change kthHighest (m+1) v ≤ a at h
      rw [max_eq_left h,tsub_eq_zero_of_le h,mul_zero,zero_add,mul_comm]
    · have hz : a < z := lt_of_not_ge h
      have hrank : r < z.toReal := by
        apply lt_of_not_ge
        intro H
        exact h (by rw [← ENNReal.ofReal_toReal (show z ≠ ⊤ from kth_finite _ _)]; exact ENNReal.ofReal_le_ofReal H)
      have hz' : 0 < z.toReal := ENNReal.toReal_pos (ne_of_gt (zero_le.trans_lt hz)) (kth_finite _ _)
      have hcnt : m+1 ≤ (success (Ici r) v).card :=
        ((kth_ge_iff (Nat.succ_pos m) v hz').mp le_rfl).trans (Finset.card_le_card (fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrank.le.trans (Finset.mem_filter.mp hj).2⟩))
      rw [min_eq_left (by omega : m ≤ (success (Ici r) v).card),max_eq_right (show a ≤ kthHighest (m+1) v from hz.le),
        mul_comm a,← mul_add,tsub_add_cancel_of_le hz.le]
  rw [revOPTWith]
  change (∫⁻ v, ((min m (success (Ici r) v).card:ℕ):ℝ≥0∞)*max a (kthHighest (m+1) v) ∂Measure.pi (fun _ : Fin n => μ)) = _
  simp_rw [eqn]
  rw [lintegral_add_left (f := fun v => (m:ℝ≥0∞)*(kthHighest (m+1) v-a)) (measurable_const.mul ((meas_rank m).sub measurable_const)),
    lintegral_const_mul' _ _ (by simp),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,add_comm]

private lemma vcg_split (s N : ℕ) (μ : Measure ℝ) (a : ℝ≥0∞) :
    revVCG s N μ = (s:ℝ≥0∞)*(∫⁻ v, min a (kthHighest (s+1) v) ∂Measure.pi (fun _ : Fin N => μ)) +
      s*(∫⁻ v, kthHighest (s+1) v-a ∂Measure.pi (fun _ : Fin N => μ)) := by
  rw [revVCG,lintegral_const_mul' _ _ (by simp),← mul_add,← lintegral_add_left (f := fun v => min a (kthHighest (s+1) v)) (measurable_const.min (meas_rank s))]
  congr 1; apply lintegral_congr; intro v
  rw [min_comm a,add_comm (min _ _),tsub_add_min]

open Classical in
theorem solution (s m n k : ℕ) (hs : s ≤ m) (Γ r : ℝ) (hΓ : Γ ∈ Icc (0:ℝ) 1)
    (halloc : Γ * (m:ℝ) ≤ s) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcap :
      ENNReal.ofReal Γ * (ENNReal.ofReal r *
        ∫⁻ v, ((min m (Finset.univ.filter (fun i : Fin n => r ≤ v i)).card:ℕ):ℝ≥0∞) ∂Measure.pi (fun _ => μ))
        ≤ (s:ℝ≥0∞) * ∫⁻ v, min (ENNReal.ofReal r) (kthHighest (s+1) v) ∂Measure.pi (fun _ : Fin (n+k) => μ)) :
    ENNReal.ofReal Γ * revOPTWith m n μ r ≤ revVCG s (n+k) μ := by
  rw [opt_split,vcg_split s (n+k) μ (ENNReal.ofReal r),mul_add]
  apply add_le_add hcap
  rw [← mul_assoc]
  have H := ENNReal.ofReal_le_ofReal halloc
  rw [ENNReal.ofReal_mul hΓ.1,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast] at H
  apply mul_le_mul' H
  let f (z : ℝ≥0∞) := z-ENNReal.ofReal r
  have hmore := more_buyers m μ f (measurable_id.sub measurable_const) (fun _ _ h => tsub_le_tsub_right h _) (Nat.le_add_right n k)
  refine hmore.trans ?_
  apply lintegral_mono
  intro v
  exact tsub_le_tsub_right (rank_antitone hs v) _

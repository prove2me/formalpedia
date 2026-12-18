-- Prove2me | solution 1 for AnonPricingLarge.mean_demand
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:20.917745+00:00
-- url     : https://prove2.me/submissions/4f4e7f3e-4d37-4c87-bbff-9940cb1bb98a

import Definitions.hex_1c.hex_ba.Def_AnonPricingLarge_AP
import Definitions.hex_4e.hex_fb.Def_AnonPricingLarge_earStar
import Definitions.hex_58.hex_a0.Def_AnonPricingLarge_betaStar

open AnonPricingLarge MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable section

private def mass (x : ℝ) (t : ℕ) := Real.exp (-x) * x ^ t / t.factorial

private lemma mass_step (x : ℝ) (t : ℕ) :
    (t + 1 : ℝ) * mass x (t+1) = x * mass x t := by
  simp [mass, Nat.factorial_succ, pow_succ]
  field_simp

private lemma mass_deriv_zero (x : ℝ) : HasDerivAt (fun z => mass z 0) (-mass x 0) x := by
  simpa [mass] using ((hasDerivAt_id x).neg.exp)

private lemma deriv_succ (x : ℝ) (t : ℕ) :
    HasDerivAt (fun z => mass z (t+1)) (mass x t - mass x (t+1)) x := by
  have hd := (((hasDerivAt_id x).neg.exp).mul (hasDerivAt_pow (t+1) x)).div_const ((t+1).factorial : ℝ)
  convert hd using 1 <;> first | rfl | (simp [mass, Nat.factorial_succ, pow_succ] <;> field_simp <;> ring)

private lemma dsum (x a : ℝ) (j : ℕ) :
    HasDerivAt (fun z => ∑ t ∈ Finset.range (j+1), (a-t) * mass z t)
      (-(∑ t ∈ Finset.range j, mass x t) - (a-j) * mass x j) x := by
  induction j with
  | zero => simpa using (mass_deriv_zero x).const_mul a
  | succ j ih =>
    simp only [Finset.sum_range_succ (n := j+1)]
    convert ih.add ((deriv_succ x j).const_mul (a-((j+1:ℕ):ℝ))) using 1 <;> first | rfl | (simp [Finset.sum_range_succ, Nat.cast_succ] <;> ring)

private lemma repr_mean (k : ℕ) (x : ℝ) : poissonMinMean k x =
    k - ∑ t ∈ Finset.range k, ((k:ℝ)-t) * mass x t := by
  simp [poissonMinMean, mass, mul_div_assoc, mul_assoc]

private lemma strict_mean (k : ℕ) (hk : 1 ≤ k) :
    StrictMonoOn (poissonMinMean k) (Set.Ioi 0) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hd (x : ℝ) : HasDerivAt (poissonMinMean (j+1))
      ((∑ t ∈ Finset.range j, mass x t) + mass x j) x := by
    simp_rw [funext (repr_mean (j+1))]
    convert (dsum x ((j+1:ℕ):ℝ) j).const_sub ((j+1:ℕ):ℝ) using 1 <;> first | rfl | (simp [Nat.cast_succ] <;> ring)
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(hd x).deriv]
  unfold mass
  positivity


private lemma mean_deriv (k : ℕ) (hk : 1 ≤ k) (x : ℝ) : HasDerivAt (poissonMinMean k)
    (∑ t ∈ Finset.range k, mass x t) x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp_rw [funext (repr_mean (j+1))]
  convert (dsum x ((j+1:ℕ):ℝ) j).const_sub ((j+1:ℕ):ℝ) using 1 <;> first | rfl | (simp [Nat.cast_succ,Finset.sum_range_succ] <;> ring)

private lemma mean_zero (k : ℕ) (hk : 1 ≤ k) : poissonMinMean k 0 = 0 := by
  rw [repr_mean]
  have he : ∑ t ∈ Finset.range k, ((k:ℝ)-t)*mass 0 t = ((k:ℝ)-((0:ℕ):ℝ))*mass 0 0 := by
    apply Finset.sum_eq_single (f:=fun t : ℕ => ((k:ℝ)-t)*mass 0 t) 0
    · intro t ht h; simp [mass,zero_pow h]
    · simp [show 0 < k by omega]
  rw [he]; simp [mass]

private lemma partial_deriv (j : ℕ) (x : ℝ) : HasDerivAt
    (fun z => ∑ t ∈ Finset.range (j+1), mass z t) (-mass x j) x := by
  induction j with
  | zero => simpa using mass_deriv_zero x
  | succ j ih =>
    simp only [Finset.sum_range_succ (n:=j+1)]
    convert ih.add (deriv_succ x j) using 1 <;> first | rfl | ring

private lemma mean_concave (k : ℕ) (hk : 1 ≤ k) : ConcaveOn ℝ (Ici 0) (poissonMinMean k) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _)
    (fun z _ => (mean_deriv k hk z).continuousAt.continuousWithinAt)
    (fun z _ => (mean_deriv k hk z).differentiableAt.differentiableWithinAt)
  simp_rw [funext (fun z => (mean_deriv k hk z).deriv)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [interior_Ici]
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun z _ => (partial_deriv j z).continuousAt.continuousWithinAt)
    (fun z _ => (partial_deriv j z).differentiableAt.differentiableWithinAt)
  intro z hz
  rw [(partial_deriv j z).deriv]
  have hz' : 0 < z := interior_subset hz
  apply neg_nonpos.mpr; unfold mass; positivity


private lemma mean_increment (j : ℕ) (z : ℝ) :
    (∑ t ∈ Finset.range (j+1), mass z t) = 1 + poissonMinMean j z - poissonMinMean (j+1) z := by
  rw [repr_mean,repr_mean,Finset.sum_range_succ (f:=fun t => (((j+1:ℕ):ℝ)-t)*mass z t),
    Finset.sum_range_succ]
  have he : (∑ t ∈ Finset.range j, (((j+1:ℕ):ℝ)-t)*mass z t) =
      (∑ t ∈ Finset.range j, ((j:ℝ)-t)*mass z t) + ∑ t ∈ Finset.range j, mass z t := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro t _; push_cast; ring
  rw [he]; push_cast; ring

private lemma tangent (j : ℕ) {z q : ℝ} (hz : 0 ≤ z) (hq : 0 ≤ q) :
    poissonMinMean (j+1) (z+q) ≤ (1-q)*poissonMinMean (j+1) z + q*(1+poissonMinMean j z) := by
  obtain he | hq' := hq.eq_or_lt
  · simp [← he]
  have hc := (mean_concave (j+1) (by omega)).neg
  have hd := (mean_deriv (j+1) (by omega) z).neg
  have h := hc.le_slope_of_hasDerivAt hz (show z+q ∈ Ici 0 from add_nonneg hz hq) (lt_add_of_pos_right _ hq') hd
  rw [slope_def_field,add_sub_cancel_left,le_div_iff₀ hq',mean_increment] at h
  change _ ≤ -poissonMinMean (j+1) (z+q) - -poissonMinMean (j+1) z at h
  linarith

private def sold {n : ℕ} (k : ℕ) (p : ℝ) (v : Fin n → ℝ) : ℝ :=
  ((min k (∑ i, if p ≤ v i then 1 else 0 : ℕ) : ℕ) : ℝ)

private lemma sold_meas {n : ℕ} (k : ℕ) (p : ℝ) : Measurable (sold (n:=n) k p) := by
  have hm : Measurable (fun v : Fin n → ℝ => ∑ i : Fin n, if p ≤ v i then (1:ℕ) else 0) := by
    apply Finset.measurable_fun_sum; intro i _
    exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) measurable_const measurable_const
  exact (measurable_of_countable ((↑) : ℕ → ℝ)).comp (measurable_const.min hm)

private lemma sold_int {n : ℕ} (k : ℕ) (p : ℝ) (F : Fin n → ProbabilityMeasure ℝ) :
    Integrable (sold k p) (profileLaw F) := by
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  apply Integrable.of_bound (sold_meas k p).aestronglyMeasurable k
  apply Filter.Eventually.of_forall; intro v; unfold sold
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact_mod_cast min_le_left k _

private lemma cap_rec {n : ℕ} (k : ℕ) (p : ℝ) (F : Fin (n+1) → ProbabilityMeasure ℝ) :
    let q := (F 0 : Measure ℝ).real (Ici p)
    let G := fun i : Fin n => F i.succ
    (∫ v, sold (k+1) p v ∂profileLaw F) =
      (1-q)*(∫ v, sold (k+1) p v ∂profileLaw G) + q*(1 + ∫ v, sold k p v ∂profileLaw G) := by
  let G := fun i : Fin n => F i.succ
  haveI : IsProbabilityMeasure (profileLaw G) := by unfold profileLaw; infer_instance
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have mp := measurePreserving_piFinSuccAbove (fun i => (F i : Measure ℝ)) 0
  let f (v : ℝ × (Fin n → ℝ)) := if p ≤ v.1 then 1+sold k p v.2 else sold (k+1) p v.2
  have he : (fun v => f (e v)) = sold (k+1) p := by
    ext v; change (if p ≤ v 0 then 1+sold k p (fun i => v i.succ) else sold (k+1) p (fun i => v i.succ)) = _
    unfold sold; rw [Fin.sum_univ_succ]; split_ifs <;> simp [min_add_add_left,← min_add_add_left,add_comm] <;> grind
  dsimp only
  rw [← he,profileLaw,mp.integral_comp']
  have hi : Integrable f ((F 0 : Measure ℝ).prod (profileLaw G)) :=
    (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp (show Integrable (fun v => f (e v)) (profileLaw F) by rw [he]; exact sold_int _ _ _)
  change (∫ z, f z ∂(F 0 : Measure ℝ).prod (profileLaw G)) = _
  rw [integral_prod f hi]
  let a := 1 + ∫ v, sold k p v ∂profileLaw G
  let b := ∫ v, sold (k+1) p v ∂profileLaw G
  have hfv (t : ℝ) : (∫ v, f (t,v) ∂profileLaw G) = b + (Ici p).indicator (fun _ => a-b) t := by
    by_cases ht : p ≤ t <;> simp [f,a,b,Set.indicator,ht,integral_add (integrable_const _) (sold_int k p G)]
  simp_rw [hfv]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ici),integral_indicator_const _ measurableSet_Ici]
  simp [a,b,G,smul_eq_mul]; ring

private lemma demand_bound {n : ℕ} (k : ℕ) (p : ℝ) (F : Fin n → ProbabilityMeasure ℝ) :
    poissonMinMean k (∑ i, (F i : Measure ℝ).real (Ici p)) ≤ ∫ v, sold k p v ∂profileLaw F := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [poissonMinMean,sold]
    | succ k => simp [mean_zero _ (by omega : 1 ≤ k+1),sold]
  | succ n ih =>
    cases k with
    | zero => simp [poissonMinMean,sold]
    | succ k =>
      rw [cap_rec,Fin.sum_univ_succ,add_comm ((F 0 : Measure ℝ).real (Ici p))]
      apply (tangent k (by positivity) ENNReal.toReal_nonneg).trans
      have hq : (F 0 : Measure ℝ).real (Ici p) ≤ 1 := measureReal_le_one
      exact add_le_add (mul_le_mul_of_nonneg_left (ih (k+1) _) (sub_nonneg.mpr hq))
        (mul_le_mul_of_nonneg_left (add_le_add_right (ih k _) _) ENNReal.toReal_nonneg)

theorem solution {n : ℕ} (k : ℕ) (p : ℝ) (hp : 0 ≤ p) (F : Fin n → ProbabilityMeasure ℝ) :
    ENNReal.ofReal (p*poissonMinMean k (∑ i, (F i : Measure ℝ).real (Ici p))) ≤ AP k F := by
  apply le_trans _ (le_iSup_of_le p (le_iSup_of_le hp le_rfl) : apRevenue k F p ≤ AP k F)
  rw [ENNReal.ofReal_mul hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (ENNReal.ofReal_le_ofReal (demand_bound k p F)).trans
  rw [ofReal_integral_eq_lintegral_ofReal (sold_int k p F) (.of_forall fun v => by unfold sold; positivity)]
  apply lintegral_mono; intro v; simp [sold,Finset.sum_boole,le_total]

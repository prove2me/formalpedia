-- Prove2me | solution 1 for BOLDSelect.Balance.bold_poisson_incorrect_selection_from_inconsistency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:25:18.374991+00:00
-- url     : https://prove2.me/submissions/a9eb6acc-4aca-47dc-ab27-1694cc258cf2

import Theorems.hex_12.hex_ac.Thm_BOLDSelect_Balance_pics_on_consistency_event_tendsto_zero
import Theorems.hex_d0.hex_5d.Thm_BOLDSelect_Balance_bold_poisson_incorrect_selection_probability_liminf_bound

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma px_hasSum (r : ℝ≥0) (γ : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-r) * (r * Real.exp γ) ^ n / (n.factorial : ℝ))
      (Real.exp (-r) * Real.exp (r * Real.exp γ)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp γ)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [mul_div_assoc] using h

lemma px_lintegral (r : ℝ≥0) (γ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp γ - 1))) := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  unfold poissonMeasure
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) *
      ENNReal.ofReal (Real.exp (γ * n)) =
      ENNReal.ofReal (Real.exp (-r) * (r * Real.exp γ) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) γ]
    ring
  simp only [smul_eq_mul] at hterm ⊢
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (px_hasSum r γ).summable,
    (px_hasSum r γ).tsum_eq, ← Real.exp_add]
  congr 2; ring

lemma px_int (r : ℝ≥0) (γ : ℝ) :
    Integrable (fun w => Real.exp (γ * id w)) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) := by
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[(poissonMeasure r).map (Nat.cast : ℕ → ℝ)]
      fun t => Real.exp (γ * id t) := Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  simp only [id]
  rw [px_lintegral]; exact ENNReal.ofReal_lt_top

lemma px_cgf (r : ℝ≥0) :
    cgf id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = fun γ => (r : ℝ) * (Real.exp γ - 1) := by
  funext γ
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[(poissonMeasure r).map (Nat.cast : ℕ → ℝ)]
      fun t => Real.exp (γ * id t) := Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  have h := ofReal_integral_eq_lintegral_ofReal (px_int r γ) hnn
  simp only [id] at h
  rw [px_lintegral] at h
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun t => (Real.exp_pos _).le)
    (Real.exp_pos _).le).mp h
  simp only [cgf, mgf, id]
  rw [h2, Real.log_exp]

lemma px_deriv (r : ℝ≥0) (γ : ℝ) :
    deriv (cgf id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) γ = (r : ℝ) * Real.exp γ := by
  rw [px_cgf r]
  have h := ((Real.hasDerivAt_exp γ).sub_const 1).const_mul (r : ℝ)
  exact h.deriv

lemma px_interior (r : ℝ≥0) :
    interior (integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) = Set.univ := by
  have : integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
    ext l; simp only [Set.mem_univ, iff_true]; exact px_int r l
  rw [this, interior_univ]

lemma pa_mean (r : ℝ≥0) :
    Integrable id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) ∧
      ∫ t, t ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = r := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) := by
    rw [px_interior]; trivial
  refine ⟨integrable_of_mem_interior_integrableExpSet h0, ?_⟩
  have h := deriv_cgf_zero h0
  rw [px_deriv, Real.exp_zero, mul_one] at h
  have hp : IsProbabilityMeasure ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  rw [probReal_univ, div_one] at h
  exact h.symm



open BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    Tendsto (fun n => P ({ω | xstar ∉
      argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)} ∩
      {ω | ∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop}))
      atTop (𝓝 0) ∧
    ENNReal.ofReal (Real.exp (-μ xstar) * ∏ y ∈ Finset.univ.erase xstar, (1 - Real.exp (-μ y))) ≤
      liminf (fun n => P ({ω | xstar ∉
        argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)} \
        {ω | ∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop}))
        atTop := by
  have hlaw' : ∀ x, Integrable id (Fam x (μ x)) ∧ ∫ t, t ∂(Fam x (μ x)) = μ x := by
    intro x
    rw [hFam, if_pos (hμpos x)]
    have := pa_mean (μ x).toNNReal
    rwa [Real.coe_toNNReal _ (hμpos x).le] at this
  have hslln : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ))
      atTop (𝓝 (μ x)) := by
    rw [ae_all_iff]; intro x
    have hint : Integrable (W x 0) P := by
      have h1 : Integrable id (P.map (W x 0)) := by
        rw [hW.law x 0]; exact (hlaw' x).1
      exact (integrable_map_measure aestronglyMeasurable_id
        (hW.meas x 0).aemeasurable).1 h1
    have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g P) (fun k => W x k)) := by
      intro i j hij
      have := hW.indep.indepFun (i := (x, i)) (j := (x, j)) (by simpa using hij)
      exact this
    have hident : ∀ i, IdentDistrib (W x i) (W x 0) P P := fun i =>
      { aemeasurable_fst := (hW.meas x i).aemeasurable
        aemeasurable_snd := (hW.meas x 0).aemeasurable
        map_eq := by rw [hW.law x i, hW.law x 0] }
    have hmean : P[W x 0] = μ x := by
      have : ∫ ω, W x 0 ω ∂P = ∫ t, t ∂(P.map (W x 0)) := by
        exact (integral_map (f := fun t : ℝ => t) (hW.meas x 0).aemeasurable
          aestronglyMeasurable_id).symm
      rw [this, hW.law x 0]
      exact (hlaw' x).2
    filter_upwards [strong_law_ae (fun k => W x k) hint hindep hident] with ω hω
    rw [hmean] at hω
    refine hω.congr (fun k => ?_)
    simp [smul_eq_mul, div_eq_inv_mul]
  have h1 := pics_on_consistency_event_tendsto_zero P W hW.meas X hXm θ0 μ xstar hxstar hslln
  have h2 := bold_poisson_incorrect_selection_probability_liminf_bound hM P Fam hFam μ hμ hμpos
    xstar hxstar W hW θ0 hθ0 X hX
  refine ⟨h1, ?_⟩
  set C : Set Ω := {ω | ∀ x : Fin M,
    Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop} with hCdef
  set E : ℕ → Set Ω := fun n => {ω | xstar ∉
    argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)} with hEdef
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  obtain ⟨c', hcc', hc'L⟩ := exists_between hc
  have hc'top : c' ≠ ⊤ := ne_top_of_lt hc'L
  have hpos : 0 < c' - c := tsub_pos_of_lt hcc'
  have ev1 : ∀ᶠ n in atTop, c' < P (E n) := Filter.eventually_lt_of_lt_liminf (hc'L.trans_le h2)
  have ev2 : ∀ᶠ n in atTop, P (E n ∩ C) < c' - c := h1.eventually (gt_mem_nhds hpos)
  have hev : ∀ᶠ n in atTop, c ≤ P (E n \ C) := by
    filter_upwards [ev1, ev2] with n hn1 hn2
    have hsplit : P (E n) ≤ P (E n ∩ C) + P (E n \ C) := measure_le_inter_add_diff P (E n) C
    have hlt : c + (c' - c) < (c' - c) + P (E n \ C) := by
      rw [add_tsub_cancel_of_le hcc'.le]
      calc c' < P (E n) := hn1
        _ ≤ P (E n ∩ C) + P (E n \ C) := hsplit
        _ ≤ (c' - c) + P (E n \ C) := by gcongr
    rw [add_comm] at hlt
    exact ((ENNReal.add_lt_add_iff_left (a := c' - c) (ENNReal.sub_ne_top hc'top)).1 hlt).le
  exact Filter.le_liminf_of_le (h := hev)

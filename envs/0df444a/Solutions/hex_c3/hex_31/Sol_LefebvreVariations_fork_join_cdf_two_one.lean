-- Prove2me | solution 1 for LefebvreVariations.fork_join_cdf_two_one
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T12:28:00.887936+00:00
-- url     : https://prove2.me/submissions/402d02ee-8af1-42a2-88bb-368894c734ff

import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section ForkJoinHelpers

private lemma gammaPDF_one_eq {r x : ℝ} :
    gammaPDF 1 r x = ENNReal.ofReal (if 0 ≤ x then r * Real.exp (-(r * x)) else 0) := by
  simp [gammaPDF, gammaPDFReal]

private lemma gammaPDF_two_eq {r x : ℝ} :
    gammaPDF 2 r x = ENNReal.ofReal (if 0 ≤ x then r ^ 2 * x * Real.exp (-(r * x)) else 0) := by
  have hg2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hp2 : (2 : ℝ) - 1 = 1 := by norm_num
  simp only [gammaPDF, gammaPDFReal, hg2, div_one, hp2, Real.rpow_one]
  rw [show r ^ (2 : ℝ) = r ^ (2 : ℕ) by norm_cast]

private lemma expMeasure_add_eq_gammaMeasure_two {r : ℝ} (hr : 0 < r) :
    ((expMeasure r).prod (expMeasure r)).map (fun p : ℝ × ℝ => p.1 + p.2) = gammaMeasure 2 r := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  refine Measure.ext fun s hs => ?_
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  rw [Measure.map_apply hadd hs, ← lintegral_indicator_one (hs.preimage hadd)]
  have hind_meas : Measurable (fun p : ℝ × ℝ => s.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2)) :=
    (measurable_const.indicator hs).comp hadd
  change ∫⁻ p, s.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2) ∂((expMeasure r).prod (expMeasure r)) = _
  rw [lintegral_prod _ hind_meas.aemeasurable]
  dsimp only
  have houter_meas : Measurable (fun x : ℝ =>
      ∫⁻ y : ℝ, s.indicator 1 (x + y) ∂volume.withDensity (gammaPDF 1 r)) :=
    hind_meas.lintegral_prod_right'
  have hg1 : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  have hg2 : Measurable (gammaPDF 2 r) := (measurable_gammaPDFReal 2 r).ennreal_ofReal
  rw [show expMeasure r = volume.withDensity (gammaPDF 1 r) from rfl,
    lintegral_withDensity_eq_lintegral_mul _ hg1 houter_meas]
  have hstep1 : ∀ x : ℝ,
      (gammaPDF 1 r * fun x => ∫⁻ y : ℝ, s.indicator 1 (x + y) ∂volume.withDensity (gammaPDF 1 r)) x =
        ∫⁻ z : ℝ, gammaPDF 1 r x * (gammaPDF 1 r (z - x) * s.indicator 1 z) := fun x => by
    dsimp only [Pi.mul_apply]
    have hinner_meas : Measurable (fun y : ℝ => s.indicator (1 : ℝ → ℝ≥0∞) (x + y)) :=
      (measurable_const.indicator hs).comp (measurable_const.add measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul _ hg1 hinner_meas]
    have hshift :
        (∫⁻ y : ℝ, (gammaPDF 1 r * fun y => s.indicator (1 : ℝ → ℝ≥0∞) (x + y)) y) =
          ∫⁻ z : ℝ, gammaPDF 1 r (z - x) * s.indicator 1 z := by
      have h := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
        (fun z : ℝ => gammaPDF 1 r (z - x) * s.indicator (1 : ℝ → ℝ≥0∞) z) x
      simpa only [Pi.mul_apply, add_sub_cancel_left] using h
    rw [hshift, ← lintegral_const_mul]
    exact (hg1.comp (measurable_id.sub_const x)).mul (measurable_const.indicator hs)
  simp_rw [hstep1]
  have h2d_meas : Measurable (Function.uncurry fun x z : ℝ =>
      gammaPDF 1 r x * (gammaPDF 1 r (z - x) * s.indicator (1 : ℝ → ℝ≥0∞) z)) :=
    (hg1.comp measurable_fst).mul
      ((hg1.comp (measurable_snd.sub measurable_fst)).mul
        ((measurable_const.indicator hs).comp measurable_snd))
  rw [lintegral_lintegral_swap h2d_meas.aemeasurable]
  have hconv : ∀ z : ℝ,
      (∫⁻ x : ℝ, gammaPDF 1 r x * (gammaPDF 1 r (z - x) * s.indicator (1 : ℝ → ℝ≥0∞) z)) =
        (gammaPDF 2 r * s.indicator (1 : ℝ → ℝ≥0∞)) z := fun z => by
    have hmul_assoc : (fun x : ℝ =>
        gammaPDF 1 r x * (gammaPDF 1 r (z - x) * s.indicator (1 : ℝ → ℝ≥0∞) z)) =
        fun x : ℝ => (gammaPDF 1 r x * gammaPDF 1 r (z - x)) * s.indicator 1 z := by
      ext x; rw [mul_assoc]
    have hmeas_prod : Measurable (fun x : ℝ => gammaPDF 1 r x * gammaPDF 1 r (z - x)) :=
      hg1.mul (hg1.comp (measurable_const.sub measurable_id))
    rw [hmul_assoc, lintegral_mul_const (s.indicator (1 : ℝ → ℝ≥0∞) z) hmeas_prod]
    dsimp only [Pi.mul_apply]
    congr 1
    by_cases hz : 0 ≤ z
    · have hfn : (fun x : ℝ => gammaPDF 1 r x * gammaPDF 1 r (z - x)) =
          (Set.Icc 0 z).indicator (fun _ => ENNReal.ofReal (r ^ 2 * Real.exp (-(r * z)))) := by
        ext x
        rw [gammaPDF_one_eq, gammaPDF_one_eq]
        by_cases hx : x ∈ Set.Icc 0 z
        · have hx0 : 0 ≤ x := hx.1
          have hzx : 0 ≤ z - x := sub_nonneg.mpr hx.2
          rw [Set.indicator_of_mem hx, if_pos hx0, if_pos hzx, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc
            r * Real.exp (-(r * x)) * (r * Real.exp (-(r * (z - x)))) =
                r ^ 2 * (Real.exp (-(r * x)) * Real.exp (-(r * (z - x)))) := by ring
            _ = r ^ 2 * Real.exp (-(r * z)) := by
                rw [← Real.exp_add]
                congr 2
                ring
        · rw [Set.indicator_of_notMem hx]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
          rcases hx with hx0 | hzx
          · rw [if_neg (not_le_of_gt hx0), ENNReal.ofReal_zero, zero_mul]
          · rw [if_neg (not_le_of_gt (sub_neg.mpr hzx)), ENNReal.ofReal_zero, mul_zero]
      rw [hfn, lintegral_indicator measurableSet_Icc, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
        gammaPDF_two_eq, if_pos hz]
      congr 1
      ring
    · have hzero : (fun x : ℝ => gammaPDF 1 r x * gammaPDF 1 r (z - x)) = fun _ => 0 := by
        ext x
        rw [gammaPDF_one_eq, gammaPDF_one_eq]
        by_cases hx0 : 0 ≤ x
        · have hzx : z - x < 0 := by linarith
          rw [if_neg (not_le_of_gt hzx), ENNReal.ofReal_zero, mul_zero]
        · rw [if_neg hx0, ENNReal.ofReal_zero, zero_mul]
      rw [hzero, lintegral_zero, gammaPDF_two_eq, if_neg hz, ENNReal.ofReal_zero]
  simp_rw [hconv]
  have hs1 : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
  rw [gammaMeasure]
  exact (lintegral_withDensity_eq_lintegral_mul volume hg2 hs1).symm.trans (lintegral_indicator_one hs)

private lemma gammaMeasure_two_Iic {r : ℝ} {t : ℝ} (ht : 0 ≤ t) :
    (gammaMeasure 2 r (Set.Iic t)).toReal = 1 - Real.exp (-(r * t)) * (1 + r * t) := by
  let g : ℝ → ℝ := fun s => r ^ 2 * s * Real.exp (-(r * s))
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic]
  have hcongr : ∫⁻ s in Set.Iic t, gammaPDF 2 r s =
      ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (g s) := by
    have hs_eq : (fun s : ℝ => (Set.Iic t).indicator (gammaPDF 2 r) s) =
        fun s : ℝ => (Set.Ioc 0 t).indicator (fun u => ENNReal.ofReal (g u)) s := by
      ext s
      by_cases hs : s ∈ Set.Ioc 0 t
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (Set.Ioc_subset_Iic_self hs),
          gammaPDF_two_eq, if_pos hs.1.le]
      · rw [Set.indicator_of_notMem hs]
        by_cases hst : s ≤ t
        · rw [Set.indicator_of_mem (show s ∈ Set.Iic t from hst), gammaPDF_two_eq]
          rw [Set.mem_Ioc, not_and_or, not_lt] at hs
          rcases hs with hs0 | hst'
          · rcases lt_or_eq_of_le hs0 with hlt | rfl
            · rw [if_neg (not_le_of_gt hlt), ENNReal.ofReal_zero]
            · simp
          · exact absurd hst hst'
        · rw [Set.indicator_of_notMem (show s ∉ Set.Iic t from hst)]
    rw [← lintegral_indicator measurableSet_Iic, hs_eq, lintegral_indicator measurableSet_Ioc]
  rw [hcongr]
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_int : IntegrableOn g (Set.Ioc 0 t) volume :=
    (hg_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] g :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => by
      dsimp [g]
      exact mul_nonneg (mul_nonneg (sq_nonneg r) hs.1.le) (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, ENNReal.toReal_ofReal]
  · rw [← intervalIntegral.integral_of_le ht]
    let F : ℝ → ℝ := fun s => -Real.exp (-(r * s)) * (1 + r * s)
    have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F (g s) s := fun s _ => by
      have hd1 : HasDerivAt (fun u : ℝ => -Real.exp (-(r * u))) (r * Real.exp (-(r * s))) s := by
        have h0 : HasDerivAt (fun u : ℝ => -(r * u)) (-r) s :=
          (((hasDerivAt_id s).const_mul r).neg).congr_deriv (by simp)
        exact (h0.exp.neg).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u : ℝ => 1 + r * u) r s := by
        simpa using ((hasDerivAt_id s).const_mul r).const_add 1
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp [g]
      ring
    have hint_g : IntervalIntegrable g volume 0 t := hg_cont.intervalIntegrable 0 t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
    dsimp [F]
    rw [mul_zero, neg_zero, Real.exp_zero]
    ring
  · exact setIntegral_nonneg measurableSet_Ioc fun s hs => by
      dsimp [g]; exact mul_nonneg (mul_nonneg (sq_nonneg r) hs.1.le) (Real.exp_nonneg _)

private lemma gammaMeasure_one_Iic {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (gammaMeasure 1 r (Set.Iic t)).toReal = 1 - Real.exp (-(r * t)) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h := cdf_expMeasure_eq hr t
  rw [if_pos ht, cdf_eq_real, expMeasure] at h
  exact h

end ForkJoinHelpers

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ₁ μ₂ : ℝ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (U G : ℕ → Ω → ℝ)
    (hU : ∀ n, Measurable (U n)) (hG : ∀ n, Measurable (G n))
    (hind : iIndepFun (fun i : Fin 2 × ℕ => ![U, G] i.1 i.2) P)
    (hlawU : ∀ n, P.map (U n) = expMeasure μ₁) (hlawG : ∀ n, P.map (G n) = expMeasure μ₂)
    (x y : ℕ) (hx : x = 2) (hy : y = 1) (t : ℝ) (ht : 0 ≤ t) :
    P.map (fun ω => ∑ i ∈ Finset.range x, U i ω) = gammaMeasure (x : ℝ) μ₁ ∧
    P.map (fun ω => ∑ i ∈ Finset.range y, G i ω) = gammaMeasure (y : ℝ) μ₂ ∧
    (P {ω | max (∑ i ∈ Finset.range x, U i ω) (∑ i ∈ Finset.range y, G i ω) ≤ t}).toReal =
      (P {ω | ∑ i ∈ Finset.range x, U i ω ≤ t}).toReal *
        (P {ω | ∑ i ∈ Finset.range y, G i ω ≤ t}).toReal ∧
    (P {ω | ∑ i ∈ Finset.range x, U i ω ≤ t}).toReal =
      1 - ∑ m ∈ Finset.range x, Real.exp (-(μ₁ * t)) * (μ₁ * t) ^ m / (m.factorial : ℝ) ∧
    (P {ω | ∑ i ∈ Finset.range y, G i ω ≤ t}).toReal =
      1 - ∑ n ∈ Finset.range y, Real.exp (-(μ₂ * t)) * (μ₂ * t) ^ n / (n.factorial : ℝ) ∧
    (((gammaMeasure (x : ℝ) μ₁).prod (gammaMeasure (y : ℝ) μ₂))
        {p : ℝ × ℝ | max p.1 p.2 ≤ t}).toReal =
      (1 - ∑ m ∈ Finset.range x, Real.exp (-(μ₁ * t)) * (μ₁ * t) ^ m / (m.factorial : ℝ)) *
        (1 - ∑ n ∈ Finset.range y, Real.exp (-(μ₂ * t)) * (μ₂ * t) ^ n / (n.factorial : ℝ)) := by
  subst hx
  subst hy
  have hP_univ : P Set.univ = 1 := by
    have : IsProbabilityMeasure (expMeasure μ₁) := isProbabilityMeasure_expMeasure hμ₁
    calc
      P Set.univ = P (U 0 ⁻¹' Set.univ) := by simp
      _ = (P.map (U 0)) Set.univ := (Measure.map_apply (hU 0) MeasurableSet.univ).symm
      _ = expMeasure μ₁ Set.univ := by rw [hlawU 0]
      _ = 1 := measure_univ
  have : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hmeas_all : ∀ i : Fin 2 × ℕ, Measurable (![U, G] i.1 i.2) := fun ⟨a, b⟩ => by
    fin_cases a
    · exact hU b
    · exact hG b
  have hsumU_eq : (fun ω => ∑ i ∈ Finset.range 2, U i ω) = fun ω => U 0 ω + U 1 ω := by
    ext ω; rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hsumG_eq : (fun ω => ∑ i ∈ Finset.range 1, G i ω) = G 0 := by
    ext ω; rw [Finset.sum_range_one]
  have hU_meas : Measurable (fun ω => ∑ i ∈ Finset.range 2, U i ω) :=
    Finset.measurable_sum _ fun i _ => hU i
  have hG_meas : Measurable (fun ω => ∑ i ∈ Finset.range 1, G i ω) :=
    Finset.measurable_sum _ fun i _ => hG i
  have hU01_indep : IndepFun (U 0) (U 1) P := by
    have hne : ((0 : Fin 2), (0 : ℕ)) ≠ ((0 : Fin 2), (1 : ℕ)) := by simp
    exact hind.indepFun hne
  have hU_pair : P.map (fun ω => (U 0 ω, U 1 ω)) = (expMeasure μ₁).prod (expMeasure μ₁) := by
    have : IsProbabilityMeasure (P.map (U 0)) := Measure.isProbabilityMeasure_map (hU 0).aemeasurable
    have : IsProbabilityMeasure (P.map (U 1)) := Measure.isProbabilityMeasure_map (hU 1).aemeasurable
    have h := (indepFun_iff_map_prod_eq_prod_map_map' (hU 0).aemeasurable (hU 1).aemeasurable
      inferInstance inferInstance).mp hU01_indep
    rwa [hlawU 0, hlawU 1] at h
  have hlaw_sumU : P.map (fun ω => ∑ i ∈ Finset.range 2, U i ω) = gammaMeasure 2 μ₁ := by
    rw [hsumU_eq]
    have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
    have hcomp : (fun ω => U 0 ω + U 1 ω) = (fun p : ℝ × ℝ => p.1 + p.2) ∘ fun ω => (U 0 ω, U 1 ω) := rfl
    rw [hcomp, ← Measure.map_map hadd ((hU 0).prodMk (hU 1)), hU_pair, expMeasure_add_eq_gammaMeasure_two hμ₁]
  have hlaw_sumG : P.map (fun ω => ∑ i ∈ Finset.range 1, G i ω) = gammaMeasure 1 μ₂ := by
    rw [hsumG_eq, hlawG 0, expMeasure]
  have hUG_indep : IndepFun (fun ω => ∑ i ∈ Finset.range 2, U i ω) (fun ω => ∑ i ∈ Finset.range 1, G i ω) P := by
    let S : Finset (Fin 2 × ℕ) := {(0, 0), (0, 1)}
    let T : Finset (Fin 2 × ℕ) := {(1, 0)}
    have hST : Disjoint S T := by decide
    have hfin := hind.indepFun_finset S T hST hmeas_all
    let φ : (S → ℝ) → ℝ := fun f => f ⟨(0, 0), by simp [S]⟩ + f ⟨(0, 1), by simp [S]⟩
    let ψ : (T → ℝ) → ℝ := fun f => f ⟨(1, 0), by simp [T]⟩
    have hφ : Measurable φ := (measurable_pi_apply _).add (measurable_pi_apply _)
    have hψ : Measurable ψ := measurable_pi_apply _
    have hc := hfin.comp hφ hψ
    simpa only [φ, ψ, hsumU_eq, hsumG_eq, Function.comp_def, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hc
  have hconj3 :
      (P {ω | max (∑ i ∈ Finset.range 2, U i ω) (∑ i ∈ Finset.range 1, G i ω) ≤ t}).toReal =
        (P {ω | ∑ i ∈ Finset.range 2, U i ω ≤ t}).toReal *
          (P {ω | ∑ i ∈ Finset.range 1, G i ω ≤ t}).toReal := by
    have hset : {ω | max (∑ i ∈ Finset.range 2, U i ω) (∑ i ∈ Finset.range 1, G i ω) ≤ t} =
        (fun ω => ∑ i ∈ Finset.range 2, U i ω) ⁻¹' Set.Iic t ∩
          (fun ω => ∑ i ∈ Finset.range 1, G i ω) ⁻¹' Set.Iic t := by
      ext ω; simp
    rw [hset, hUG_indep.measure_inter_preimage_eq_mul _ _ measurableSet_Iic measurableSet_Iic,
      ENNReal.toReal_mul]
    rfl
  have hconj4 :
      (P {ω | ∑ i ∈ Finset.range 2, U i ω ≤ t}).toReal =
        1 - ∑ m ∈ Finset.range 2, Real.exp (-(μ₁ * t)) * (μ₁ * t) ^ m / (m.factorial : ℝ) := by
    have hmeas : P {ω | ∑ i ∈ Finset.range 2, U i ω ≤ t} = gammaMeasure 2 μ₁ (Set.Iic t) := by
      rw [← hlaw_sumU, Measure.map_apply hU_meas measurableSet_Iic]
      rfl
    rw [hmeas, gammaMeasure_two_Iic ht, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, mul_one, div_one]
    ring
  have hconj5 :
      (P {ω | ∑ i ∈ Finset.range 1, G i ω ≤ t}).toReal =
        1 - ∑ n ∈ Finset.range 1, Real.exp (-(μ₂ * t)) * (μ₂ * t) ^ n / (n.factorial : ℝ) := by
    have hmeas : P {ω | ∑ i ∈ Finset.range 1, G i ω ≤ t} = gammaMeasure 1 μ₂ (Set.Iic t) := by
      rw [← hlaw_sumG, Measure.map_apply hG_meas measurableSet_Iic]
      rfl
    rw [hmeas, gammaMeasure_one_Iic hμ₂ ht, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one]
  have hconj6 :
      (((gammaMeasure ((2 : ℕ) : ℝ) μ₁).prod (gammaMeasure ((1 : ℕ) : ℝ) μ₂))
          {p : ℝ × ℝ | max p.1 p.2 ≤ t}).toReal =
        (1 - ∑ m ∈ Finset.range 2, Real.exp (-(μ₁ * t)) * (μ₁ * t) ^ m / (m.factorial : ℝ)) *
          (1 - ∑ n ∈ Finset.range 1, Real.exp (-(μ₂ * t)) * (μ₂ * t) ^ n / (n.factorial : ℝ)) := by
    have hset : {p : ℝ × ℝ | max p.1 p.2 ≤ t} = Set.Iic t ×ˢ Set.Iic t := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iic]; exact max_le_iff
    have : IsProbabilityMeasure (gammaMeasure ((1 : ℕ) : ℝ) μ₂) :=
      isProbabilityMeasure_gammaMeasure (by norm_num) hμ₂
    rw [hset, Measure.prod_prod, ENNReal.toReal_mul]
    norm_num only
    rw [gammaMeasure_two_Iic ht, gammaMeasure_one_Iic hμ₂ ht,
      Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, mul_one, div_one]
    ring
  exact ⟨by simpa using hlaw_sumU, by simpa using hlaw_sumG, hconj3, hconj4, hconj5, hconj6⟩

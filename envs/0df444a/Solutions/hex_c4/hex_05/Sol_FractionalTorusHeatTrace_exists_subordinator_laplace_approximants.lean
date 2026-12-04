-- Prove2me | solution 1 for FractionalTorusHeatTrace.exists_subordinator_laplace_approximants
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-02T15:10:49.522306+00:00
-- url     : https://prove2.me/submissions/10b0fd0f-d250-4e07-9514-e98c1a5b1665

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FractionalTorusHeatTrace

/-- Recursive `k`-fold additive convolution power of a measure on `ℝ`. -/
private noncomputable def convPow (ν : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | k + 1 => ((convPow ν k).prod ν).map (Prod.fst + Prod.snd)

private lemma convPow_univ (ν : Measure ℝ) [IsFiniteMeasure ν] (k : ℕ) :
    convPow ν k Set.univ = (ν Set.univ) ^ k := by
  induction k with
  | zero => simp [convPow]
  | succ k ih =>
    have : IsFiniteMeasure (convPow ν k) :=
      ⟨by rw [ih]; exact ENNReal.pow_lt_top (measure_lt_top ν Set.univ)⟩
    rw [convPow, Measure.map_apply (measurable_fst.add measurable_snd) MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, ih, pow_succ]

private lemma convPow_isFinite (ν : Measure ℝ) [IsFiniteMeasure ν] (k : ℕ) :
    IsFiniteMeasure (convPow ν k) :=
  ⟨by rw [convPow_univ]; exact ENNReal.pow_lt_top (measure_lt_top ν Set.univ)⟩

private lemma convPow_Iio_zero (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν (Set.Iio 0) = 0) (k : ℕ) :
    convPow ν k (Set.Iio 0) = 0 := by
  induction k with
  | zero =>
    simp [convPow]
  | succ k ih =>
    have := convPow_isFinite ν k
    rw [convPow, Measure.map_apply (measurable_fst.add measurable_snd) measurableSet_Iio]
    have hsub : (Prod.fst + Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Iio 0 ⊆
        (Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio 0) := by
      rintro ⟨x, y⟩ hxy
      change x + y < 0 at hxy
      by_cases hx : x < 0
      · exact Or.inl ⟨hx, trivial⟩
      · have hx0 : 0 ≤ x := not_lt.mp hx
        have hy : y < 0 := by linarith
        exact Or.inr ⟨trivial, Set.mem_Iio.mpr hy⟩
    refine le_antisymm ?_ bot_le
    calc
      ((convPow ν k).prod ν) ((Prod.fst + Prod.snd : ℝ × ℝ → ℝ) ⁻¹' Set.Iio 0)
          ≤ ((convPow ν k).prod ν) ((Set.Iio 0 ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio 0)) :=
            measure_mono hsub
      _ ≤ ((convPow ν k).prod ν) (Set.Iio 0 ×ˢ Set.univ) +
          ((convPow ν k).prod ν) (Set.univ ×ˢ Set.Iio 0) :=
            measure_union_le _ _
      _ = convPow ν k (Set.Iio 0) * ν Set.univ + convPow ν k Set.univ * ν (Set.Iio 0) := by
            rw [Measure.prod_prod, Measure.prod_prod]
      _ = 0 := by simp [ih, hν]

private lemma convPow_lintegral_exp (ν : Measure ℝ) [IsFiniteMeasure ν]
    (lam : ℝ) (k : ℕ) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-lam * u)) ∂(convPow ν k) =
      (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-lam * u)) ∂ν) ^ k := by
  induction k with
  | zero =>
    simp [convPow]
  | succ k ih =>
    have := convPow_isFinite ν k
    have hm : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-lam * u))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
    rw [convPow, lintegral_map hm (measurable_fst.add measurable_snd)]
    have hfac : ∀ p : ℝ × ℝ,
        ENNReal.ofReal (Real.exp (-lam * ((Prod.fst + Prod.snd : ℝ × ℝ → ℝ) p))) =
        ENNReal.ofReal (Real.exp (-lam * p.1)) * ENNReal.ofReal (Real.exp (-lam * p.2)) := by
      intro p
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; change -lam * (p.1 + p.2) = -lam * p.1 + -lam * p.2; ring
    simp_rw [hfac]
    rw [lintegral_prod_mul hm.aemeasurable hm.aemeasurable, ih, pow_succ]

/-- Exact Lévy–Khintchine integral identity:
`(σ / Γ(1 - σ)) * ∫_{(0,∞)} (1 - exp(-λ x)) x^(-1-σ) dx = λ^σ` for `σ ∈ (0, 1)`, `λ ≥ 0`. -/
private lemma levy_khintchine_identity (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (lam : ℝ) (hlam : 0 ≤ lam) :
    IntegrableOn (fun x : ℝ => (σ / Real.Gamma (1 - σ)) * (1 - Real.exp (-lam * x)) * x ^ (-1 - σ))
      (Set.Ioi 0) volume ∧
    ∫ x in Set.Ioi 0,
      (σ / Real.Gamma (1 - σ)) * (1 - Real.exp (-lam * x)) * x ^ (-1 - σ) = lam ^ σ := by
  have hΓpos : 0 < Real.Gamma (1 - σ) := Real.Gamma_pos_of_pos (by linarith)
  have hcpos : 0 < σ / Real.Gamma (1 - σ) := div_pos hσ0 hΓpos
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp only [neg_zero, zero_mul, Real.exp_zero, sub_self, mul_zero, zero_mul,
      Real.zero_rpow hσ0.ne']
    exact ⟨integrableOn_zero, integral_zero _ _⟩
  · -- Compute the `ENNReal` integral via Tonelli
    have hftc : ∀ x : ℝ, 0 < x →
        1 - Real.exp (-lam * x) =
          ∫ u in Set.Ioo 0 x, lam * Real.exp (-lam * u) := by
      intro x hx
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun s => -Real.exp (-lam * s)) (lam * Real.exp (-lam * u)) u := by
        intro u _
        have h1 : HasDerivAt (fun s => -lam * s) (-lam) u := by
          simpa using (hasDerivAt_id u).const_mul (-lam)
        exact ((Real.hasDerivAt_exp (-lam * u)).comp u h1).neg.congr_deriv (by ring)
      have hcont : ContinuousOn (fun u => lam * Real.exp (-lam * u)) (Set.uIcc 0 x) :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      have hII := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
      rw [intervalIntegral.integral_of_le hx.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hII
      simp only [mul_zero, Real.exp_zero] at hII
      linarith
    have hlint :
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam * x)) * x ^ (-1 - σ)) =
        ENNReal.ofReal (lam ^ σ * Real.Gamma (1 - σ) / σ) := by
      have hstep1 :
          ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam * x)) * x ^ (-1 - σ)) =
          ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ),
            (if u < x then ENNReal.ofReal (lam * Real.exp (-lam * u) * x ^ (-1 - σ)) else 0) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have h1 : ENNReal.ofReal (1 - Real.exp (-lam * x)) =
            ∫⁻ u in Set.Ioo 0 x, ENNReal.ofReal (lam * Real.exp (-lam * u)) := by
          rw [hftc x hx, ofReal_integral_eq_lintegral_ofReal]
          · exact ((continuous_const.mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc).mono_set
              Set.Ioo_subset_Icc_self
          · exact ae_of_all _ fun u => mul_nonneg hlam_pos.le (Real.exp_pos _).le
        have hle0 : -lam * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le) hx.out.le
        rw [ENNReal.ofReal_mul (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hle0)),
          h1, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        rw [← lintegral_indicator measurableSet_Ioo,
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun u => ?_
        by_cases hu0 : 0 < u
        · by_cases hux : u < x
          · simp [Set.indicator, hu0, hux, ENNReal.ofReal_mul (mul_nonneg hlam_pos.le (Real.exp_pos _).le)]
          · simp [Set.indicator, hu0, hux]
        · simp [Set.indicator, hu0]
      rw [hstep1]
      -- Swap integrals with Tonelli
      have hmeas : Measurable (fun p : ℝ × ℝ =>
          if p.2 < p.1 then ENNReal.ofReal (lam * Real.exp (-lam * p.2) * p.1 ^ (-1 - σ)) else 0) := by
        refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
        exact ENNReal.measurable_ofReal.comp
          ((measurable_const.mul (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_snd))).mul
            (measurable_fst.pow_const (-1 - σ)))
      rw [lintegral_lintegral_swap hmeas.aemeasurable]
      -- Evaluate inner x-integral for each u > 0
      have hstep2 :
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioi (0 : ℝ),
            (if u < x then ENNReal.ofReal (lam * Real.exp (-lam * u) * x ^ (-1 - σ)) else 0) =
          ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (lam * Real.exp (-lam * u) * (u ^ (-σ) / σ)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hinner_eq :
            (∫⁻ x in Set.Ioi (0 : ℝ),
              if u < x then ENNReal.ofReal (lam * Real.exp (-lam * u) * x ^ (-1 - σ)) else 0) =
            ENNReal.ofReal (lam * Real.exp (-lam * u)) *
              ∫⁻ x in Set.Ioi u, ENNReal.ofReal (x ^ (-1 - σ)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun x => ?_
          by_cases hux : u < x
          · have hx0 : 0 < x := lt_trans hu hux
            simp [Set.indicator, hux, hx0,
              ENNReal.ofReal_mul (mul_nonneg hlam_pos.le (Real.exp_pos _).le)]
          · simp [Set.indicator, hux]
        rw [hinner_eq]
        have hpow_int : IntegrableOn (fun x : ℝ => x ^ (-1 - σ)) (Set.Ioi u) volume :=
          integrableOn_Ioi_rpow_of_lt (by linarith) hu
        have hpow_val : ∫ x in Set.Ioi u, x ^ (-1 - σ) = u ^ (-σ) / σ := by
          rw [integral_Ioi_rpow_of_lt (by linarith) hu]
          have : -1 - σ + 1 = -σ := by ring
          rw [this]; field_simp [hσ0.ne']
        rw [← ofReal_integral_eq_lintegral_ofReal hpow_int
              (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
                Real.rpow_nonneg (lt_trans hu hx).le _),
          hpow_val, ← ENNReal.ofReal_mul (mul_nonneg hlam_pos.le (Real.exp_pos _).le)]
      rw [hstep2]
      -- Evaluate outer u-integral via Gamma function and scaling v = λ u
      have hgamma_int : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ ((1 - σ) - 1))
          (Set.Ioi 0) volume :=
        Real.GammaIntegral_convergent (by linarith)
      have hscaled_int : IntegrableOn (fun u : ℝ => lam * Real.exp (-lam * u) * (u ^ (-σ) / σ))
          (Set.Ioi 0) volume := by
        have hcomp := (integrableOn_Ioi_comp_mul_left_iff
          (fun v : ℝ => Real.exp (-v) * v ^ ((1 - σ) - 1)) 0 hlam_pos).mpr
          (by simpa [mul_zero] using hgamma_int)
        refine IntegrableOn.congr_fun (hcomp.const_mul (lam ^ (σ + 1) / σ)) (fun u hu => ?_)
          measurableSet_Ioi
        have hu0 : 0 < u := hu
        have h1 : (lam * u) ^ ((1 - σ) - 1) = lam ^ (-σ) * u ^ (-σ) := by
          have : (1 - σ) - 1 = -σ := by ring
          rw [this, Real.mul_rpow hlam_pos.le hu0.le]
        rw [h1]
        have hpow : lam ^ (σ + 1) * lam ^ (-σ) = lam := by
          rw [← Real.rpow_add hlam_pos, show σ + 1 + -σ = 1 by ring, Real.rpow_one]
        calc
          (lam ^ (σ + 1) / σ) * (Real.exp (-(lam * u)) * (lam ^ (-σ) * u ^ (-σ)))
              = (lam ^ (σ + 1) * lam ^ (-σ)) * (Real.exp (-lam * u) * (u ^ (-σ) / σ)) := by
                rw [neg_mul]; ring
          _ = lam * Real.exp (-lam * u) * (u ^ (-σ) / σ) := by
                rw [hpow]; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hscaled_int
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
              have hu0 : 0 < u := hu
              positivity)]
      congr 1
      have hscale : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(lam * u)) * (lam * u) ^ ((1 - σ) - 1) =
          lam⁻¹ * Real.Gamma (1 - σ) := by
        rw [integral_comp_mul_left_Ioi (fun v => Real.exp (-v) * v ^ ((1 - σ) - 1)) 0 hlam_pos,
          mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral (by linarith)]
      have hrew : ∫ u in Set.Ioi (0 : ℝ), lam * Real.exp (-lam * u) * (u ^ (-σ) / σ) =
          (lam ^ (σ + 1) / σ) *
            ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(lam * u)) * (lam * u) ^ ((1 - σ) - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have h1 : (lam * u) ^ ((1 - σ) - 1) = lam ^ (-σ) * u ^ (-σ) := by
          have : (1 - σ) - 1 = -σ := by ring
          rw [this, Real.mul_rpow hlam_pos.le hu.le]
        rw [h1, neg_mul]
        have h2 : lam ^ (σ + 1) * lam ^ (-σ) = lam := by
          rw [← Real.rpow_add hlam_pos, show σ + 1 + -σ = 1 by ring, Real.rpow_one]
        calc
          lam * Real.exp (-(lam * u)) * (u ^ (-σ) / σ)
              = (lam / σ) * (Real.exp (-(lam * u)) * u ^ (-σ)) := by ring
          _ = ((lam ^ (σ + 1) * lam ^ (-σ)) / σ) * (Real.exp (-(lam * u)) * u ^ (-σ)) := by rw [h2]
          _ = lam ^ (σ + 1) / σ * (Real.exp (-(lam * u)) * (lam ^ (-σ) * u ^ (-σ))) := by ring
      rw [hrew, hscale]
      have h3 : lam ^ (σ + 1) * lam⁻¹ = lam ^ σ := by
        rw [Real.rpow_add hlam_pos, Real.rpow_one, mul_assoc, mul_inv_cancel₀ hlam_pos.ne', mul_one]
      calc
        lam ^ (σ + 1) / σ * (lam⁻¹ * Real.Gamma (1 - σ))
            = (lam ^ (σ + 1) * lam⁻¹) * Real.Gamma (1 - σ) / σ := by ring
        _ = lam ^ σ * Real.Gamma (1 - σ) / σ := by rw [h3]
    -- Deduce IntegrableOn and exact real integral from the finite lintegral
    have hnonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 - Real.exp (-lam * x)) * x ^ (-1 - σ) := by
      intro x hx
      have hxpos : 0 < x := hx
      exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
        (Real.rpow_nonneg hxpos.le _)
    have hbase_int : IntegrableOn (fun x : ℝ => (1 - Real.exp (-lam * x)) * x ^ (-1 - σ))
        (Set.Ioi 0) volume := by
      refine ⟨?_, ?_⟩
      · exact ((continuous_const.sub (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn.mul
          (continuousOn_id.rpow_const fun x hx => Or.inl hx.out.ne')).aestronglyMeasurable
          measurableSet_Ioi
      · rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg)]
        rw [hlint]; exact ENNReal.ofReal_lt_top
    have hbase_val : ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) * x ^ (-1 - σ) =
        lam ^ σ * Real.Gamma (1 - σ) / σ := by
      have h := ofReal_integral_eq_lintegral_ofReal hbase_int
        (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg)
      rw [hlint] at h
      exact (ENNReal.ofReal_eq_ofReal_iff
        (setIntegral_nonneg measurableSet_Ioi hnonneg) (by positivity)).mp h
    refine ⟨?_, ?_⟩
    · have hmul := hbase_int.const_mul (σ / Real.Gamma (1 - σ))
      exact IntegrableOn.congr_fun hmul (fun x _ => by ring) measurableSet_Ioi
    · simp_rw [mul_assoc]
      rw [integral_const_mul, hbase_val]
      field_simp [hσ0.ne', hΓpos.ne']

theorem exists_subordinator_laplace_approximants_proof
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ μ : ℕ → Measure ℝ,
      (∀ n, IsProbabilityMeasure (μ n)) ∧
      (∀ n, μ n (Set.Iio 0) = 0) ∧
      (∀ n (lam : ℝ), 0 ≤ lam →
        Real.exp (-lam ^ (α / 2)) ≤ ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n)) ∧
      (∀ lam : ℝ, 0 ≤ lam →
        Filter.Tendsto (fun n => ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n))
          Filter.atTop (nhds (Real.exp (-lam ^ (α / 2))))) := by
  let σ : ℝ := α / 2
  have hσ0 : 0 < σ := half_pos hα0
  have hσ1 : σ < 1 := by dsimp [σ]; linarith
  have hΓpos : 0 < Real.Gamma (1 - σ) := Real.Gamma_pos_of_pos (by linarith)
  let c : ℝ := σ / Real.Gamma (1 - σ)
  have hcpos : 0 < c := div_pos hσ0 hΓpos
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have ha_pos : ∀ n, 0 < a n := fun n => inv_pos.mpr (by positivity)
  -- Truncated Lévy measure ν n on [a n, ∞)
  let w : ℕ → ℝ → ℝ≥0∞ := fun n x =>
    (Set.Ici (a n)).indicator (fun x => ENNReal.ofReal (c * x ^ (-1 - σ))) x
  let ν : ℕ → Measure ℝ := fun n => volume.withDensity (w n)
  let M : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ σ / Real.Gamma (1 - σ)
  have hM_nonneg : ∀ n, 0 ≤ M n := fun n => by positivity
  have hν_univ : ∀ n, ν n Set.univ = ENNReal.ofReal (M n) := by
    intro n
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator measurableSet_Ici]
    have hint : IntegrableOn (fun x : ℝ => c * x ^ (-1 - σ)) (Set.Ici (a n)) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by linarith) (ha_pos n)).const_mul c
    rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ici fun x hx =>
            mul_nonneg hcpos.le (Real.rpow_nonneg ((ha_pos n).le.trans hx) _))]
    congr 1
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) (ha_pos n)]
    have h1 : -1 - σ + 1 = -σ := by ring
    rw [h1]
    have h2 : (a n) ^ (-σ) = ((n : ℝ) + 1) ^ σ := by
      dsimp [a]; rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
    rw [h2]; dsimp [c, M]; field_simp [hσ0.ne', hΓpos.ne']
  have hν_fin : ∀ n, IsFiniteMeasure (ν n) := fun n =>
    ⟨by rw [hν_univ n]; exact ENNReal.ofReal_lt_top⟩
  have hν_supp : ∀ n, ν n (Set.Iio 0) = 0 := by
    intro n
    rw [withDensity_apply _ measurableSet_Iio]
    refine (setLIntegral_congr_fun measurableSet_Iio fun x hx => ?_).trans (lintegral_zero)
    have hnot : x ∉ Set.Ici (a n) := by
      simp only [Set.mem_Ici, not_le]; exact lt_trans hx (ha_pos n)
    simp [w, Set.indicator_of_notMem hnot]
  have hexp_tsum : ∀ x : ℝ, ∑' k : ℕ, x ^ k / (k.factorial : ℝ) = Real.exp x :=
    fun x => (congrFun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) x).symm
  -- Compound Poisson probability measure μ n
  let μ : ℕ → Measure ℝ := fun n =>
    Measure.sum fun k : ℕ =>
      ENNReal.ofReal (Real.exp (-M n) / (k.factorial : ℝ)) • convPow (ν n) k
  have hμ_prob : ∀ n, IsProbabilityMeasure (μ n) := by
    intro n
    have := hν_fin n
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : ∀ k : ℕ,
        (ENNReal.ofReal (Real.exp (-M n) / (k.factorial : ℝ)) • convPow (ν n) k) Set.univ =
        ENNReal.ofReal (Real.exp (-M n) * ((M n) ^ k / (k.factorial : ℝ))) := by
      intro k
      rw [Measure.smul_apply, smul_eq_mul, convPow_univ, hν_univ n,
        ← ENNReal.ofReal_pow (hM_nonneg n), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((Real.summable_pow_div_factorial (M n)).mul_left _),
      tsum_mul_left, hexp_tsum,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  have hμ_supp : ∀ n, μ n (Set.Iio 0) = 0 := by
    intro n
    have := hν_fin n
    rw [Measure.sum_apply _ measurableSet_Iio]
    simp [convPow_Iio_zero (ν n) (hν_supp n)]
  -- Explicit Laplace transform of μ n
  have hμ_lap : ∀ n (lam : ℝ), 0 ≤ lam →
      ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n) =
        Real.exp (-(∫ x in Set.Ici (a n), c * (1 - Real.exp (-lam * x)) * x ^ (-1 - σ))) := by
    intro n lam hlam
    have := hν_fin n
    have := hμ_prob n
    let ψn : ℝ := ∫ x in Set.Ici (a n), c * (1 - Real.exp (-lam * x)) * x ^ (-1 - σ)
    let Ln : ℝ := ∫ x in Set.Ici (a n), c * x ^ (-1 - σ) * Real.exp (-lam * x)
    have hint1 : IntegrableOn (fun x : ℝ => c * x ^ (-1 - σ)) (Set.Ici (a n)) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by linarith) (ha_pos n)).const_mul c
    have hint2 : IntegrableOn (fun x : ℝ => c * x ^ (-1 - σ) * Real.exp (-lam * x))
        (Set.Ici (a n)) volume := by
      refine hint1.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ici fun x hx => ?_)
      · exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun x hx =>
            Or.inl (lt_of_lt_of_le (ha_pos n) hx).ne')).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable
          measurableSet_Ici
      · have hxpos : 0 < x := lt_of_lt_of_le (ha_pos n) hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (mul_nonneg hcpos.le (Real.rpow_nonneg hxpos.le (-1 - σ))) (Real.exp_pos _).le)]
        have hexp : Real.exp (-lam * x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith [mul_nonneg hcpos.le (Real.rpow_nonneg hxpos.le (-1 - σ))]
    have hLn_nonneg : 0 ≤ Ln := setIntegral_nonneg measurableSet_Ici fun x hx =>
      mul_nonneg (mul_nonneg hcpos.le (Real.rpow_nonneg ((ha_pos n).le.trans hx) _))
        (Real.exp_pos _).le
    have hM_eq : M n = ∫ x in Set.Ici (a n), c * x ^ (-1 - σ) := by
      have h := hν_univ n
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_indicator measurableSet_Ici,
        ← ofReal_integral_eq_lintegral_ofReal hint1
          (ae_restrict_of_forall_mem measurableSet_Ici fun x hx =>
            mul_nonneg hcpos.le (Real.rpow_nonneg ((ha_pos n).le.trans hx) _))] at h
      have hInt1_nonneg : 0 ≤ ∫ x in Set.Ici (a n), c * x ^ (-1 - σ) :=
        setIntegral_nonneg measurableSet_Ici fun x (hx : a n ≤ x) =>
          mul_nonneg hcpos.le (Real.rpow_nonneg ((ha_pos n).le.trans hx) (-1 - σ))
      exact (ENNReal.ofReal_eq_ofReal_iff (hM_nonneg n) hInt1_nonneg).mp h.symm
    have hsub : M n - Ln = ψn := by
      rw [hM_eq, ← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ici fun x _ => by ring
    have hν_lap : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-lam * u)) ∂(ν n) = ENNReal.ofReal Ln := by
      have hw_meas : Measurable (w n) :=
        (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))).indicator
          measurableSet_Ici
      have hm_exp : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-lam * u))) :=
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
      dsimp only [ν]
      rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas hm_exp]
      have hrew : (fun x => w n x * ENNReal.ofReal (Real.exp (-lam * x))) =
          (Set.Ici (a n)).indicator (fun x => ENNReal.ofReal (c * x ^ (-1 - σ) * Real.exp (-lam * x))) := by
        funext x
        by_cases hx : x ∈ Set.Ici (a n)
        · simp [w, Set.indicator_of_mem hx,
            ENNReal.ofReal_mul (mul_nonneg hcpos.le (Real.rpow_nonneg ((ha_pos n).le.trans hx) _))]
        · simp [w, Set.indicator_of_notMem hx]
      simp only [Pi.mul_apply]
      rw [hrew, lintegral_indicator measurableSet_Ici,
        ← ofReal_integral_eq_lintegral_ofReal hint2
          (ae_restrict_of_forall_mem measurableSet_Ici fun x hx =>
            mul_nonneg (mul_nonneg hcpos.le (Real.rpow_nonneg ((ha_pos n).le.trans hx) _))
              (Real.exp_pos _).le)]
    have hμ_lint : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-lam * u)) ∂(μ n) =
        ENNReal.ofReal (Real.exp (-ψn)) := by
      rw [lintegral_sum_measure]
      have hterm : ∀ k : ℕ,
          ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-lam * u)) ∂
            (ENNReal.ofReal (Real.exp (-M n) / (k.factorial : ℝ)) • convPow (ν n) k) =
          ENNReal.ofReal (Real.exp (-M n) * (Ln ^ k / (k.factorial : ℝ))) := by
        intro k
        rw [lintegral_smul_measure, smul_eq_mul, convPow_lintegral_exp, hν_lap,
          ← ENNReal.ofReal_pow hLn_nonneg, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((Real.summable_pow_div_factorial Ln).mul_left _),
        tsum_mul_left, hexp_tsum,
        ← Real.exp_add, show -M n + Ln = -(M n - Ln) by ring, hsub]
    have hμ_int : Integrable (fun u : ℝ => Real.exp (-lam * u)) (μ n) := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1 ?_
      have hnonneg : ∀ᵐ u ∂(μ n), 0 ≤ u := by
        rw [ae_iff]; simpa [Set.Iio, not_le] using hμ_supp n
      filter_upwards [hnonneg] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have h := ofReal_integral_eq_lintegral_ofReal hμ_int (ae_of_all _ fun u => (Real.exp_pos _).le)
    rw [hμ_lint] at h
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le).mp h
  refine ⟨μ, hμ_prob, hμ_supp, ?_, ?_⟩
  · intro n lam hlam
    rw [hμ_lap n lam hlam]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    obtain ⟨hint, hval⟩ := levy_khintchine_identity σ hσ0 hσ1 lam hlam
    rw [← hval]
    refine setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        have hxpos : 0 < x := hx
        mul_nonneg (mul_nonneg hcpos.le (sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (by nlinarith)))) (Real.rpow_nonneg hxpos.le _))
      (ae_of_all _ fun x hx => lt_of_lt_of_le (ha_pos n) hx)
  · intro lam hlam
    simp_rw [hμ_lap _ lam hlam]
    refine (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp ?_
    obtain ⟨hint, hval⟩ := levy_khintchine_identity σ hσ0 hσ1 lam hlam
    rw [← hval]
    have hrew : ∀ n, ∫ x in Set.Ici (a n), c * (1 - Real.exp (-lam * x)) * x ^ (-1 - σ) =
        ∫ x in Set.Ioi 0, (Set.Ici (a n)).indicator
          (fun x => c * (1 - Real.exp (-lam * x)) * x ^ (-1 - σ)) x := by
      intro n
      have hint_set : Set.Ioi (0 : ℝ) ∩ Set.Ici (a n) = Set.Ici (a n) :=
        Set.inter_eq_right.mpr (fun x hx => lt_of_lt_of_le (ha_pos n) hx)
      rw [← integral_indicator measurableSet_Ici]
      symm
      rw [← integral_indicator measurableSet_Ioi, Set.indicator_indicator, hint_set]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence
      (fun x => c * (1 - Real.exp (-lam * x)) * x ^ (-1 - σ))
      (fun n => hint.aestronglyMeasurable.indicator measurableSet_Ici)
      hint
      (fun n => ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_) ?_
    · have hxpos : 0 < x := hx
      have hg0 : 0 ≤ c * (1 - Real.exp (-lam * x)) * x ^ (-1 - σ) :=
        mul_nonneg (mul_nonneg hcpos.le (sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (by nlinarith)))) (Real.rpow_nonneg hxpos.le _)
      by_cases hxm : x ∈ Set.Ici (a n)
      · rw [Set.indicator_of_mem hxm, Real.norm_eq_abs, abs_of_nonneg hg0]
      · rw [Set.indicator_of_notMem hxm, norm_zero]; exact hg0
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt x⁻¹
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hle : a n ≤ x := by
        dsimp [a]
        rw [inv_le_comm₀ (by positivity) hx]
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact Set.indicator_of_mem hle _

end FractionalTorusHeatTrace

theorem solution
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    ∃ μ : ℕ → Measure ℝ,
      (∀ n, IsProbabilityMeasure (μ n)) ∧
      (∀ n, μ n (Set.Iio 0) = 0) ∧
      (∀ n (lam : ℝ), 0 ≤ lam →
        Real.exp (-lam ^ (α / 2)) ≤ ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n)) ∧
      (∀ lam : ℝ, 0 ≤ lam →
        Filter.Tendsto (fun n => ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n))
          Filter.atTop (nhds (Real.exp (-lam ^ (α / 2))))) := by
  exact FractionalTorusHeatTrace.exists_subordinator_laplace_approximants_proof α hα0 hα2

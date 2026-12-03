-- Prove2me | solution 1 for Kyprianou.Ch05.karamataTauberianZero
-- status  : ACCEPTED   (disprove)
-- author  : @daga2
-- created : 2026-12-03T03:03:44.890007+00:00
-- url     : https://prove2.me/submissions/83e97bed-f1b7-4a4c-966b-ca105f695182

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- Counterexample measure: Lebesgue measure on `[0,∞)` plus an infinite
atom at `x = 1`. The cumulative at `x → 0+` never sees the atom, but the
Laplace transform at `θ → ∞` is infinite because of it. -/
private noncomputable def ceU : Measure Real :=
  (volume : Measure Real).restrict (Set.Ici 0) + (⊤ : ℝ≥0∞) • Measure.dirac 1

private theorem hL_one : SlowlyVaryingAtZero (fun _ : Real => 1) := by
  unfold SlowlyVaryingAtZero RegularlyVaryingAtZero
  constructor
  · intro x hx
    simp
  · intro lam hlam
    rw [Real.rpow_zero]
    exact tendsto_const_nhds.congr'
      (Filter.Eventually.of_forall fun x => by simp)

private theorem ceU_support : ceU (Set.Iio (0 : Real)) = 0 := by
  unfold ceU
  rw [Measure.add_apply]
  have hvol : (volume.restrict (Set.Ici (0 : Real))) (Set.Iio 0) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iio]
    have hempty : Set.Iio (0 : Real) ∩ Set.Ici 0 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨hy1, hy2⟩
      have h1 : y < 0 := hy1
      have h2 : (0 : Real) ≤ y := hy2
      exact (not_le_of_gt h1) h2
    rw [hempty, measure_empty]
  have hdirac : ((⊤ : ℝ≥0∞) • Measure.dirac (1 : Real)) (Set.Iio 0) = 0 := by
    rw [Measure.smul_apply]
    simp [Measure.dirac_apply]
  rw [hvol, hdirac, add_zero]

/-- On `(0,1)` the cumulative is exactly `x`: the atom at `1` is outside. -/
private theorem ceU_cum (x : Real) (hx0 : 0 < x) (hx1 : x < 1) :
    cumulativePotential ceU x = ENNReal.ofReal x := by
  unfold cumulativePotential ceU
  rw [Measure.add_apply]
  have hvol : (volume.restrict (Set.Ici (0 : Real))) (Set.Icc 0 x)
      = ENNReal.ofReal x := by
    rw [Measure.restrict_apply measurableSet_Icc]
    have hsub : Set.Icc (0 : Real) x ∩ Set.Ici 0 = Set.Icc 0 x :=
      Set.inter_eq_left.mpr Set.Icc_subset_Ici_self
    rw [hsub, Real.volume_Icc, sub_zero]
  have hdirac : ((⊤ : ℝ≥0∞) • Measure.dirac (1 : Real)) (Set.Icc 0 x) = 0 := by
    have hnot : (1 : Real) ∉ Set.Icc 0 x := by
      simp only [Set.mem_Icc, not_and, not_le]
      exact fun _ => hx1
    have h0 : Measure.dirac (1 : Real) (Set.Icc 0 x) = 0 := by
      rw [Measure.dirac_apply]
      exact Set.indicator_of_notMem hnot 1
    rw [Measure.smul_apply, h0, smul_zero]
  rw [hvol, hdirac, add_zero]

/-- The cumulative ratio is eventually `1` as `x → 0+`. -/
private theorem ceU_cum_tendsto :
    Tendsto (fun x : Real => (cumulativePotential ceU x).toReal /
        (x ^ (1 : Real) * (fun _ : Real => 1) x / Real.Gamma (1 + 1)))
      (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1) := by
  have hev : (fun x : Real => (cumulativePotential ceU x).toReal /
        (x ^ (1 : Real) * (fun _ : Real => 1) x / Real.Gamma (1 + 1)))
      =ᶠ[nhdsWithin (0 : Real) (Set.Ioi 0)] fun _ : Real => 1 := by
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (show (0 : Real) < 1 by norm_num)] with x hx1 hx0
    have hx0' : 0 < x := hx0
    rw [ceU_cum x hx0' hx1, ENNReal.toReal_ofReal hx0'.le, Real.rpow_one]
    have hG : Real.Gamma (1 + 1 : Real) = 1 := by
      rw [show (1 : Real) + 1 = 2 by norm_num]
      exact Real.Gamma_two
    rw [hG]
    simp [hx0'.ne']
  exact tendsto_const_nhds.congr' hev.symm

/-- The Laplace transform is infinite for every `θ`: the infinite atom
contributes `e^{-θ} • ⊤ = ⊤`. -/
private theorem ceU_laplace_top (θ : Real) :
    positiveLaplace ceU θ = ⊤ := by
  have h1 : (∫⁻ x, ENNReal.ofReal (Real.exp (-θ * x))
        ∂((⊤ : ℝ≥0∞) • Measure.dirac (1 : Real))) = ⊤ := by
    rw [MeasureTheory.lintegral_smul_measure, MeasureTheory.lintegral_dirac,
      smul_eq_mul, mul_one]
    exact ENNReal.top_mul (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have h2 : (∫⁻ x, ENNReal.ofReal (Real.exp (-θ * x))
        ∂((⊤ : ℝ≥0∞) • Measure.dirac (1 : Real))) ≤ positiveLaplace ceU θ := by
    refine MeasureTheory.lintegral_mono' ?_ le_rfl
    show (⊤ : ℝ≥0∞) • Measure.dirac (1 : Real) ≤
      (volume : Measure Real).restrict (Set.Ici 0) +
        (⊤ : ℝ≥0∞) • Measure.dirac (1 : Real)
    exact MeasureTheory.Measure.le_add_left le_rfl
  exact top_unique (h1 ▸ h2)

/-- Hence the Laplace ratio is eventually `0` and cannot tend to `1`. -/
private theorem ceU_not_laplace :
    ¬ Tendsto (fun theta : Real => (positiveLaplace ceU theta).toReal /
        (theta ^ (-(1 : Real)) * (fun _ : Real => 1) (1 / theta)))
      atTop (nhds 1) := by
  intro h
  have hev : (fun theta : Real => (positiveLaplace ceU theta).toReal /
        (theta ^ (-(1 : Real)) * (fun _ : Real => 1) (1 / theta)))
      =ᶠ[atTop] fun _ : Real => 0 := by
    filter_upwards [eventually_gt_atTop (0 : Real)] with θ hθ
    rw [ceU_laplace_top θ, ENNReal.toReal_top]
    simp
  have h0 : Tendsto (fun _ : Real => (0 : Real)) atTop (nhds 1) := h.congr' hev
  have h0' : Tendsto (fun _ : Real => (0 : Real)) atTop (nhds (0 : Real)) :=
    tendsto_const_nhds
  have h01 : (1 : Real) = 0 := tendsto_nhds_unique h0 h0'
  exact one_ne_zero h01

/-- Disproof of Corollary 5.15 as stated: the infinite atom at `x = 1`.
With `L ≡ 1`, `ρ = 1` and `U = volume|[0,∞) + ⊤ • δ₁`, every hypothesis
holds and the cumulative ratio is `1` as `x → 0+`, but the Laplace
transform is infinite, so the Laplace ratio is `0`, not `1`. The
classical theorem assumes the Laplace transform is finite (equivalently
local finiteness); the Lean statement omits it. (WillR's V2,
`karamataTauberianZeroV2`, adds finiteness of the Laplace transform and
measurability of the density, and is proved.) -/
theorem solution :
    ¬ (∀ (U : Measure Real) (L : Real → Real) (rho : Real)
      (hL : SlowlyVaryingAtZero L)
      (hRho : 0 ≤ rho)
      (hSupport : U (Set.Iio (0 : Real)) = 0),
      ((Tendsto
         (fun theta : Real =>
           (positiveLaplace U theta).toReal /
             (theta ^ (-rho) * L (1 / theta)))
         atTop (nhds 1)) ↔
       (Tendsto
         (fun x : Real =>
           (cumulativePotential U x).toReal /
             (x ^ rho * L x / Real.Gamma (1 + rho)))
         (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1))) ∧
      (0 < rho →
        ∀ (u : Real → Real),
          U = ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
            (fun x : Real => ENNReal.ofReal (u x)) →
          (∀ x : Real, 0 ≤ x → 0 ≤ u x) →
          UltimatelyMonotoneAtZero u →
          ((Tendsto
             (fun theta : Real =>
               (positiveLaplace U theta).toReal /
                 (theta ^ (-rho) * L (1 / theta)))
             atTop (nhds 1)) ↔
           (Tendsto
             (fun x : Real =>
               u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
             (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1))))) := by
  intro h
  obtain ⟨h1, -⟩ := h ceU (fun _ => 1) 1 hL_one (by norm_num) ceU_support
  exact ceU_not_laplace (h1.mpr ceU_cum_tendsto)

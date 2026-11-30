-- Prove2me | solution 1 for LiCriterion.separation_radius_exists_of_summable_inv_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:52.3798+00:00
-- url     : https://prove2.me/submissions/170eab38-cf4c-494d-8723-daf520299491

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_85.hex_18.Thm_LiCriterion_NontrivialZero_ne_one
import Theorems.hex_75.hex_4d.Thm_LiCriterion_one_div_le_quarter_of_one_div_sq_le_sixteenth
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hgenus : Summable (fun (ρ : NontrivialZero) => (1 : ℝ) / ‖ρ.val‖ ^ 2)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) r,
      (z ≠ 1) ∧ (∀ ρ : NontrivialZero, z ≠ 1 - 1/(ρ.val)) := by
  classical
  -- Genus‑1 summability implies `(1/‖ρ‖²) → 0` along `cofinite`, hence eventually
  -- `(1/‖ρ‖²) ≤ 1/16`, so the exceptional set is finite.
  have hsmallSq :
      ∀ᶠ ρ : NontrivialZero in Filter.cofinite, (1 : ℝ) / ‖ρ.val‖ ^ 2 ≤ (1 / 16 : ℝ) :=
    hgenus.tendsto_cofinite_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 16)
  have hcomp :
      ({ρ : NontrivialZero | (1 : ℝ) / ‖ρ.val‖ ^ 2 ≤ (1 / 16 : ℝ)} : Set NontrivialZero)ᶜ.Finite :=
    (Filter.mem_cofinite).1 (show
      ({ρ : NontrivialZero | (1 : ℝ) / ‖ρ.val‖ ^ 2 ≤ (1 / 16 : ℝ)} : Set NontrivialZero) ∈
        (Filter.cofinite : Filter NontrivialZero) from hsmallSq)
  have hbad_fin :
      ({ρ : NontrivialZero | (1 / 16 : ℝ) < (1 : ℝ) / ‖ρ.val‖ ^ 2} :
        Set NontrivialZero).Finite := by
    simpa [Set.compl_ofPred, not_le] using hcomp
  let bad : Finset NontrivialZero := hbad_fin.toFinset
  -- Define the pole corresponding to a zero.
  let pole : NontrivialZero → ℂ := fun ρ => (1 : ℂ) - (1 : ℂ) / ρ.val
  -- If `ρ ∉ bad` then `(1/‖ρ‖²) ≤ 1/16`, hence `(1/‖ρ‖) ≤ 1/4`, hence `‖pole ρ‖ ≥ 3/4`.
  have h_pole_far_of_not_bad :
      ∀ ρ : NontrivialZero, ρ ∉ bad → (3 / 4 : ℝ) ≤ ‖pole ρ‖ := by
    intro ρ hρ
    have hρ_smallSq : (1 : ℝ) / ‖ρ.val‖ ^ 2 ≤ (1 / 16 : ℝ) := by
      have : ¬ (1 / 16 : ℝ) < (1 : ℝ) / ‖ρ.val‖ ^ 2 := by
        intro hlt
        have : ρ ∈ (bad : Set NontrivialZero) := by
          have : ρ ∈
              ({ρ : NontrivialZero | (1 / 16 : ℝ) < (1 : ℝ) / ‖ρ.val‖ ^ 2} :
                Set NontrivialZero) :=
            hlt
          have : ρ ∈ hbad_fin.toFinset := (hbad_fin.mem_toFinset (a := ρ)).2 this
          simpa [bad] using this
        exact hρ (by simpa using this)
      exact le_of_not_gt this
    have hρ_small : (1 : ℝ) / ‖ρ.val‖ ≤ (1 / 4 : ℝ) :=
      one_div_le_quarter_of_one_div_sq_le_sixteenth (x := ‖ρ.val‖) (norm_nonneg _) hρ_smallSq
    have h_inv_norm : ‖(1 : ℂ) / ρ.val‖ ≤ (1 / 4 : ℝ) := by
      simpa [norm_div, norm_one] using hρ_small
    have htri :
        ‖(1 : ℂ)‖ - ‖(1 : ℂ) / ρ.val‖ ≤ ‖pole ρ‖ := by
      simpa [pole] using norm_sub_norm_le (1 : ℂ) ((1 : ℂ) / ρ.val)
    have hlow : (3 / 4 : ℝ) ≤ ‖(1 : ℂ)‖ - ‖(1 : ℂ) / ρ.val‖ := by
      have : (3 / 4 : ℝ) ≤ (1 : ℝ) - ‖(1 : ℂ) / ρ.val‖ := by linarith [h_inv_norm]
      simpa using this
    exact le_trans hlow htri
  -- For the finite exceptional set, take half the minimum of their pole norms.
  by_cases hbad_empty : bad = ∅
  · refine ⟨(1 / 2 : ℝ), by norm_num, by norm_num, ?_⟩
    intro z hz
    have hz_norm : ‖z‖ < (1 / 2 : ℝ) := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    constructor
    · intro hz1
      have : ‖z‖ = 1 := by simp [hz1]
      nlinarith
    · intro ρ hzρ
      have hfar : (3 / 4 : ℝ) ≤ ‖pole ρ‖ := by
        -- when `bad = ∅`, every `ρ` is "not bad"
        have : ρ ∉ bad := by simp [hbad_empty]
        exact h_pole_far_of_not_bad ρ this
      have hz_ge : (1 / 2 : ℝ) ≤ ‖pole ρ‖ := by
        have : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) := by norm_num
        exact le_trans this hfar
      have : ‖z‖ ≥ (1 / 2 : ℝ) := by simpa [pole, hzρ] using hz_ge
      exact (not_lt_of_ge this) hz_norm
  · have hbad_nonempty : bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hbad_empty
    let vals : Finset ℝ := bad.image (fun ρ : NontrivialZero => ‖pole ρ‖)
    have hvals_nonempty : vals.Nonempty := by
      simpa [vals, Finset.image_nonempty] using hbad_nonempty
    let δ : ℝ := vals.min' hvals_nonempty
    have hδ_pos : 0 < δ := by
      have hpos_each : ∀ x ∈ vals, (0 : ℝ) < x := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨ρ, hρ_bad, rfl⟩
        -- `pole ρ ≠ 0` since `ρ ≠ 1`
        have hρ1 : (ρ.val : ℂ) ≠ 1 := NontrivialZero.ne_one ρ
        have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
        have hpole_ne : pole ρ ≠ 0 := by
          intro h
          have hdiv : (1 : ℂ) = (1 : ℂ) / ρ.val := sub_eq_zero.mp h
          have hdiv' : (1 : ℂ) / ρ.val = (1 : ℂ) := hdiv.symm
          have : (ρ.val : ℂ) = 1 := by
            -- multiply by ρ.val
            have : (ρ.val : ℂ) * ((1 : ℂ) / ρ.val) = (ρ.val : ℂ) * (1 : ℂ) := by
              simp [hdiv']
            have : (1 : ℂ) = (ρ.val : ℂ) := by
              simpa [div_eq_mul_inv, hρ0] using this
            exact this.symm
          exact hρ1 this
        exact norm_pos_iff.mpr hpole_ne
      have hmin_mem : δ ∈ vals := vals.min'_mem hvals_nonempty
      exact hpos_each δ hmin_mem
    -- Choose r = min(1 / 2, δ/2).
    let r : ℝ := min (1 / 2 : ℝ) (δ / 2)
    refine ⟨r, ?_, ?_, ?_⟩
    · have : 0 < δ / 2 := by nlinarith [hδ_pos]
      exact lt_min (by norm_num) this
    · have : r < 1 := by
        have : (1 / 2 : ℝ) < 1 := by norm_num
        exact lt_of_le_of_lt (min_le_left _ _) this
      simpa [r] using this
    · intro z hz
      have hz_norm : ‖z‖ < r := by
        simpa [Metric.mem_ball, dist_zero_right, r] using hz
      constructor
      · intro hz1
        have hz_eq : ‖z‖ = 1 := by simp [hz1]
        have hz_lt1 : ‖z‖ < (1 : ℝ) :=
          lt_of_lt_of_le hz_norm (le_trans (min_le_left _ _) (le_of_lt (by norm_num)))
        exact (ne_of_lt hz_lt1) hz_eq
      · intro ρ hzρ
        by_cases hρ_bad : ρ ∈ bad
        · have hδ_le : δ ≤ ‖pole ρ‖ := by
            have hx : ‖pole ρ‖ ∈ vals := Finset.mem_image_of_mem _ hρ_bad
            -- `δ` is the minimum of `vals`.
            exact vals.min'_le _ hx
          have hr_le : r ≤ ‖pole ρ‖ := by
            have hr_le_delta_half : r ≤ δ / 2 := min_le_right _ _
            have hdelta_half_le_delta : δ / 2 ≤ δ := by nlinarith [le_of_lt hδ_pos]
            exact le_trans (le_trans hr_le_delta_half hdelta_half_le_delta) hδ_le
          have : ‖z‖ ≥ r := by simpa [pole, hzρ] using hr_le
          exact (not_lt_of_ge this) hz_norm
        · have hfar : (3 / 4 : ℝ) ≤ ‖pole ρ‖ := h_pole_far_of_not_bad ρ hρ_bad
          have hr_le : r ≤ ‖pole ρ‖ := by
            have hr_le_half : r ≤ (1 / 2 : ℝ) := min_le_left _ _
            have hhalf_le : (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) := by norm_num
            exact le_trans (le_trans hr_le_half hhalf_le) hfar
          have : ‖z‖ ≥ r := by simpa [pole, hzρ] using hr_le
          exact (not_lt_of_ge this) hz_norm
end LiCriterion

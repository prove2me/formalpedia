-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.exp_neg_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:01:53.455203+00:00
-- url     : https://prove2.me/submissions/528ceb89-1f54-45ca-8995-fae1f5e869b7

import Definitions.hex_1a.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_HaarPolar
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Definitions.hex_5b.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (-δ * t) ≤ C * (1 + t) ^ (-(N : ℝ)) := by
  set M : ℝ := (N : ℝ) + 1 with hMdef
  have hM : 0 < M := by positivity
  set m : ℝ := min 1 (δ / M) with hmdef
  have hm0 : 0 < m := lt_min one_pos (div_pos hδ hM)
  refine ⟨(m ^ N)⁻¹, by positivity, fun t ht => ?_⟩
  have hle : m * (1 + t) ≤ Real.exp (δ * t / M) := by
    have h1 : m ≤ 1 := min_le_left _ _
    have h2 : m ≤ δ / M := min_le_right _ _
    have h3 : m * t ≤ δ / M * t := mul_le_mul_of_nonneg_right h2 ht
    have h4 := Real.add_one_le_exp (δ * t / M)
    have h5 : δ * t / M = δ / M * t := by ring
    nlinarith
  have hpow : (m * (1 + t)) ^ N ≤ Real.exp (δ * t) := by
    calc (m * (1 + t)) ^ N ≤ Real.exp (δ * t / M) ^ N := pow_le_pow_left₀ (by positivity) hle N
      _ = Real.exp (N * (δ * t / M)) := (Real.exp_nat_mul _ N).symm
      _ ≤ Real.exp (δ * t) := by
          refine Real.exp_le_exp.2 ?_
          have hdt : 0 ≤ δ * t := by positivity
          rw [mul_div_assoc', div_le_iff₀ hM]
          nlinarith
  have hpos : 0 < (m * (1 + t)) ^ N := by positivity
  rw [Real.rpow_neg (by linarith), Real.rpow_natCast, neg_mul, Real.exp_neg, ← mul_inv, ← mul_pow]
  exact inv_anti₀ hpos hpow
end ReciprocityTheory.ChartRestriction.DS.S7

-- Prove2me | Theorems.hex_19.hex_57.Thm_UpperTheory_ideal_norm_log_height
-- name    : UpperTheory.ideal_norm_log_height
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:06:23.891098+00:00
-- url     : https://prove2.me/theorems/195774b4-bf37-5bc2-86a6-5d537ccd5822
-- title:
--   Upper Theory: ideal norm log height
-- statement:
--   The Upper Theory construction uses the ideal norm log height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IdealNormLogHeight.lean#L167-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IdealNormLogHeight.lean#L167-L193

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_75.hex_15.Def_Development_AutomorphicArithmetic_DivisorFrames_IdealNormLogHeight
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad
open scoped nonZeroDivisors Pointwise
open UpperTheory.IdealSupremumPower

theorem UpperTheory.ideal_norm_log_height :
    ∀ (K : Type) [Field K] [NumberField K] (𝔞 : Submodule (𝓞 K) K) (a : K), 𝔞.FG → a ∈ 𝔞 → a ≠ 0 → ∃ (n : ℕ) (c : K), 0 < n ∧ c ≠ 0 ∧ (∀ w : AbsoluteValue K ℝ, IsNonarchimedean w → sSup ((fun b => w b) '' (𝔞 : Set K)) ^ n = w c) ∧ (n : ℝ) * (Real.log ((Submodule.span (𝓞 K) {a}).toAddSubgroup.relIndex 𝔞.toAddSubgroup : ℝ) - ∑ σ : K →+* ℂ, Real.log ‖σ a‖) = -∑ σ : K →+* ℂ, Real.log ‖σ c‖ := by sorry

-- Prove2me | Theorems.hex_0f.hex_ff.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_zero_line
-- name    : UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.zero_line
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:23.362265+00:00
-- url     : https://prove2.me/theorems/0fff0f67-8edd-4b9f-993c-cd19f19c5f83
-- title:
--   KX: zero line
-- statement:
--   The KX construction uses the zero line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/ZeroLine.lean#L96-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/SpectralOperatorNorms/HeightTwoBlocks/ZeroLine.lean#L96-L120

import Mathlib
import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX

theorem UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.zero_line (J : ℝ → ℂ) (hJ : Continuous J) (h : ∀ β : ℝ → ℂ, Continuous β → HasCompactSupport β →
    ∫ t, conj (β t * Complex.exp ((2 * t : ℝ) : ℂ)) * J t
      ∂(volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (Real.exp (-4 * t))) = 0) (t₀ : ℝ) : J t₀ = 0 := by sorry

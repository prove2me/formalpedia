-- Prove2me | Theorems.hex_31.hex_0a.Thm_GlobalTheory_BorelParam_iteratedDeriv_pow_smul_zero
-- name    : GlobalTheory.BorelParam.iteratedDeriv_pow_smul_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:02:06.588127+00:00
-- url     : https://prove2.me/theorems/310a86b6-f99c-564b-9a13-8ee272fbb6aa
-- title:
--   Borel Param: iterated Deriv pow smul zero
-- statement:
--   The Borel Param construction uses the iterated Deriv pow smul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormIteratedFDerivScaleSnd.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormIteratedFDerivScaleSnd.lean#L23-L26

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_d2.hex_25.Def_ReciprocityTheory_L2DbarEstimates_Localization_ChartA
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormIteratedFDerivScaleSnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Function
open scoped ContDiff
open GlobalTheory GlobalTheory.BorelParam
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem GlobalTheory.BorelParam.iteratedDeriv_pow_smul_zero (m n : ℕ) (c : G) :
    iteratedDeriv n (fun t : ℝ => t ^ m • c) 0 = if n = m then (m.factorial : ℝ) • c else 0 := by sorry

-- Prove2me | Theorems.hex_23.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Num_classList_length_of_mem_support
-- name    : GlobalTheory.CompanionTheory.Ar.Num.classList_length_of_mem_support
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:47:18.042572+00:00
-- url     : https://prove2.me/theorems/2350add7-2af9-5a8b-a0c7-633e328751b5
-- title:
--   Num: class List length of mem support
-- statement:
--   The Num construction uses the class List length of mem support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/VerticalPairPowerSumVanish.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/VerticalPairPowerSumVanish.lean#L13-L20

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_fc.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberMulExpandStatement
import Definitions.hex_6c.hex_47.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberRenameStatement
import Definitions.hex_d0.hex_59.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FibreComponentDivisorPropertiesStatement
import Definitions.hex_fb.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalPairPowerSumVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.classList_length_of_mem_support {K σ : Type} (cls : σ → K → ℤ) {m : ℕ}
    {G : MvPolynomial σ ℝ} (hG : G.IsHomogeneous m) {μ : σ →₀ ℕ} (hμ : μ ∈ G.support) :
    (classList cls μ).length = m := by sorry

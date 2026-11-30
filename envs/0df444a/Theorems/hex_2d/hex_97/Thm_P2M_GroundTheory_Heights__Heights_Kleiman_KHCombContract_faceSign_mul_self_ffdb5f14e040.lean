-- Prove2me | Theorems.hex_2d.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCombContract_faceSign_mul_self_ffdb5f14e040
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCombContract_faceSign_mul_self_ffdb5f14e040
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T03:26:37.060652+00:00
-- url     : https://prove2.me/theorems/2d974d54-544b-4f39-ade4-b7401624f48b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHComb Contract face Sign mul self ffdb5f14e040: P2 M Ground Theory Heights  Heights Kleiman KHComb Contract face Sign mul self ffdb5f14e040
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHComb Contract face Sign mul self ffdb5f14e040 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHComb Contract face Sign mul self ffdb5f14e040 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCombContract.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCombContract.lean#L40-L42

import Mathlib
import Definitions.hex_4e.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombContractSt
import Definitions.hex_97.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCombContract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KHFree
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCombContract
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCombContract_faceSign_mul_self_ffdb5f14e040 (T : ∀ k, Finset (ι k)) (l : K) (i : ι l) :
    KH.faceSign T l i * KH.faceSign T l i = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCombContract».«faceSign_mul_self» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCombContract_faceSign_mul_self_ffdb5f14e040

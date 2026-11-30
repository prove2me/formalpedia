-- Prove2me | Theorems.hex_2b.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_block_gt_a4fb301a2491
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_block_gt_a4fb301a2491
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:29:19.551352+00:00
-- url     : https://prove2.me/theorems/2b5066c7-a712-5846-a019-d7e35f87ad06
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech DSq face Sign block gt a4fb301a2491: P2 M Ground Theory Heights  Heights Kleiman KHCech DSq face Sign block gt a4fb301a2491
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech DSq face Sign block gt a4fb301a2491 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech DSq face Sign block gt a4fb301a2491 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L99-L103

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_block_gt_a4fb301a2491 (I : ∀ k, Finset (ι k)) {k k' : K} (hk : k < k') (i : ι k) (i' : ι k') :
    KH.faceSign (rem I ⟨k', i'⟩) k i = KH.faceSign I k i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechDSq».«faceSign_block_gt» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_block_gt_a4fb301a2491

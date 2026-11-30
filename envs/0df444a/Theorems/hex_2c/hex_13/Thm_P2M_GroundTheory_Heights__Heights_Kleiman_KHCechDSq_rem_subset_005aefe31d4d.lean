-- Prove2me | Theorems.hex_2c.hex_13.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_subset_005aefe31d4d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_subset_005aefe31d4d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:29:30.230679+00:00
-- url     : https://prove2.me/theorems/2c135989-b087-5566-9a51-8d86753d2839
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech DSq rem subset 005aefe31d4d: P2 M Ground Theory Heights  Heights Kleiman KHCech DSq rem subset 005aefe31d4d
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech DSq rem subset 005aefe31d4d construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech DSq rem subset 005aefe31d4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L31-L32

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_subset_005aefe31d4d (I : ∀ k, Finset (ι k)) (p : Σ k, ι k) (l : K) : rem I p l ⊆ I l := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechDSq».«rem_subset» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_subset_005aefe31d4d

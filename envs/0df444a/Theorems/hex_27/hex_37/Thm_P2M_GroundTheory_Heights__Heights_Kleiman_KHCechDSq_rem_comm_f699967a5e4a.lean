-- Prove2me | Theorems.hex_27.hex_37.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_comm_f699967a5e4a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_comm_f699967a5e4a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:29:28.213932+00:00
-- url     : https://prove2.me/theorems/27371546-34ec-5bfa-ae40-257497c7671f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech DSq rem comm f699967a5e4a: P2 M Ground Theory Heights  Heights Kleiman KHCech DSq rem comm f699967a5e4a
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech DSq rem comm f699967a5e4a construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech DSq rem comm f699967a5e4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L34-L38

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_comm_f699967a5e4a (I : ∀ k, Finset (ι k)) (p q : Σ k, ι k) : rem (rem I p) q = rem (rem I q) p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechDSq».«rem_comm» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_comm_f699967a5e4a

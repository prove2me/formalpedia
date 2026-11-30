-- Prove2me | Theorems.hex_12.hex_70.Thm_GroundTheory_Automorphic_Reduction_ANK_unique
-- name    : GroundTheory.Automorphic.Reduction.ANK_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:51:07.177056+00:00
-- url     : https://prove2.me/theorems/127033b4-8eed-5b28-823b-8c0e57e5b027
-- title:
--   Reduction: ANK unique
-- statement:
--   The Reduction construction uses the ANK unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L73-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolumeGL.lean#L73-L106

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
variable {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.ANK_unique {a a' : diagPosSubgroup (Fin n) 𝕜} {u u' : upperUnipotentSubgroup (Fin n) 𝕜}
    {k k' : unitaryGroup (Fin n) 𝕜}
    (h : (a : GL (Fin n) 𝕜) * u * Unitary.toUnits k = (a' : GL (Fin n) 𝕜) * u' * Unitary.toUnits k') :
    a = a' ∧ u = u' := by sorry

-- Prove2me | solution 1 for GlobalTheory.AltConv.isUnit_one_add_of_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:24:11.915468+00:00
-- url     : https://prove2.me/submissions/78272298-6d7f-4b1f-8d82-54b8b12ad8be

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_e5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.AltConv
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.AltConv
theorem _root_.solution {P : Mat E a} (hP : P * P = 0) : IsUnit (1 + P) := by
  refine ⟨⟨1 + P, 1 - P, ?_, ?_⟩, rfl⟩
  · calc (1 + P) * (1 - P) = 1 - P * P := by noncomm_ring
      _ = 1 := by rw [hP, sub_zero]
  · calc (1 - P) * (1 + P) = 1 - P * P := by noncomm_ring
      _ = 1 := by rw [hP, sub_zero]
end GlobalTheory.AltConv

-- Prove2me | solution 1 for GlobalTheory.AltConv.one_sub_mulL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:24:29.867739+00:00
-- url     : https://prove2.me/submissions/d6cdb805-c5e2-4be7-8b08-10f9ece66c1e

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
theorem _root_.solution (P : Mat E a) (w : Lie E a) :
    (1 - mulL P) w = toL ((1 - P) * Matrix.of w) := by
  show w - toL (P * Matrix.of w) = _
  rw [Matrix.sub_mul, Matrix.one_mul]; rfl
end GlobalTheory.AltConv

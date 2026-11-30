-- Prove2me | solution 1 for GlobalTheory.SiegDist.ee_nat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:22:20.497635+00:00
-- url     : https://prove2.me/submissions/f1d7fa53-6650-4bb8-bd58-e3e12b4b9d21

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_24.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductDistributionRelationStatement
import Definitions.hex_8d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSmoothedThetaQProductDistributionStatement
import Definitions.hex_ba.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SgDistribution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
noncomputable section
open GlobalTheory GlobalTheory.SiegDist
namespace GlobalTheory.SiegDist
theorem _root_.solution (n : ℕ) (z : ℂ) : ee (n * z) = ee z ^ n := by
  unfold ee; rw [← Complex.exp_nat_mul]; ring_nf
end GlobalTheory.SiegDist

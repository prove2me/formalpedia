-- Prove2me | solution 1 for GlobalTheory.T.tensorPowerFirstFactorAdjoinFinset_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:00.989922+00:00
-- url     : https://prove2.me/submissions/c371c307-9669-48ff-8d2b-b654bc8108f1

import Mathlib
import Definitions.hex_fd.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPowerFirstFactorAdjoinFinsetIsIntegral
import Mathlib
import Definitions.hex_74.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstAndFinite
import Definitions.hex_d1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPowerFirstFactorAdjoinFinsetIsIntegralStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.IsIntegral R A] (k : ℕ) (F : Finset A), Algebra.IsIntegral R (firstAndFinite R A k F) := by
  first | (exact @GlobalTheory.EtC.firstAndFinite_isIntegral) | (exact GlobalTheory.EtC.firstAndFinite_isIntegral) | (intros; apply GlobalTheory.EtC.firstAndFinite_isIntegral  <;> assumption)
end _root_.GlobalTheory.T

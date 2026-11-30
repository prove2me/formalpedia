-- Prove2me | solution 1 for GlobalTheory.T.tensorPowerFirstFactorAdjoinFinset_fg_over_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:48:04.797952+00:00
-- url     : https://prove2.me/submissions/7a7629a3-eb4c-45b8-be19-2d33dfca5346

import Mathlib
import Definitions.hex_29.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPowerFirstFactorAdjoinFinsetFgOverFirst
import Mathlib
import Definitions.hex_74.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstAndFinite
import Definitions.hex_f6.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPowerFirstFactorAdjoinFinsetFgOverFirstStatement
import Theorems.hex_9d.hex_44.Thm_GlobalTheory_EtC_firstAndFinite_fg_over_first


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
theorem _root_.solution : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (k : ℕ) (F : Finset A), ∃ F' : Finset (firstAndFinite R A k F), Algebra.adjoin R (Set.range (firstIncl R A k F) ∪ (F' : Set (firstAndFinite R A k F))) = ⊤ := by
  first | (exact @GlobalTheory.EtC.firstAndFinite_fg_over_first) | (exact GlobalTheory.EtC.firstAndFinite_fg_over_first) | (intros; apply GlobalTheory.EtC.firstAndFinite_fg_over_first  <;> assumption)
end _root_.GlobalTheory.T

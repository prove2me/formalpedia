-- Prove2me | solution 1 for GlobalTheory.CarryCent.commute_of_commute_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:29:52.849602+00:00
-- url     : https://prove2.me/submissions/912f5926-7dab-4a7e-96e9-042265f6653c

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_cc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqAevalOfCommute
import Definitions.hex_c8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormConjNormalizeAndDegreeOneStatement
import Definitions.hex_1e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConjStatement
import Definitions.hex_79.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTripleFrobeniusTwistOrderFixedPointsStatement
import Definitions.hex_bb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapCentralizerRegularTwistedCentraliser
import Theorems.hex_53.hex_31.Thm_GlobalTheory_CentralizerSeparable_matrix_eq_aeval_of_commute


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.CarryCent
namespace GlobalTheory.CarryCent
theorem _root_.solution {K : Type} [Field K] {n : ℕ} (N A B : Matrix (Fin n) (Fin n) K)
    (hN : N.charpoly.Separable) (hA : Commute A N) (hB : Commute B N) : Commute A B := by
  obtain ⟨q, rfl⟩ := GlobalTheory.CentralizerSeparable.matrix_eq_aeval_of_commute n N A hN hA
  obtain ⟨q', rfl⟩ := GlobalTheory.CentralizerSeparable.matrix_eq_aeval_of_commute n N B hN hB
  change _ * _ = _ * _
  rw [← map_mul, ← map_mul, mul_comm]
end GlobalTheory.CarryCent

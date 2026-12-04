-- Prove2me | solution 1 for GlobalTheory.T.exists_trBasis_mem_of_isLocalRingOfVarietyPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:29:05.210563+00:00
-- url     : https://prove2.me/submissions/bf124ec9-093d-43f8-b922-067931f63512

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTrBasisMemOfIsLocalRingOfVarietyPoint
import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_a5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTrBasisMemOfIsLocalRingOfVarietyPointStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FieldPair
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] (c : ℂ →+* K) (R : Subring K) (n : ℕ), IsLocModel c R →
    (∃ x : Fin n → K, TrBasis c x) → ∃ xi : Fin n → R, TrBasis c (fun j => (xi j : K)) := by
  first | exact @GlobalTheory.FieldPair.exists_trBasis_mem_of_isLocModel | exact GlobalTheory.FieldPair.exists_trBasis_mem_of_isLocModel | (intros; apply GlobalTheory.FieldPair.exists_trBasis_mem_of_isLocModel <;> assumption)
end _root_.GlobalTheory.T

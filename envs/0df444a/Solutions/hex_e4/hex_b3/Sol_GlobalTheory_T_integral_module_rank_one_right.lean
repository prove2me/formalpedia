-- Prove2me | solution 1 for GlobalTheory.T.integral_module_rank_one_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:04:47.378936+00:00
-- url     : https://prove2.me/submissions/b3fc37b6-441d-4125-8444-1fe7f738bef9

import Mathlib
import Definitions.hex_c7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneRight
import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_3a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneRightStatement
import Theorems.hex_b8.hex_ec.Thm_GlobalTheory_TorFin_intMod_vecMulVec_row


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (A : Type) [Ring A] [Algebra ℂ A] (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A), IsLieRep ρ → ∀ v φ : Fin n → ℂ, φ ⬝ᵥ v = 1 → IsIntMod (invAlg ρ) (leftIdl ρ {Y | ∃ ψ, ψ ⬝ᵥ v = 0 ∧ Y = vecMulVec v ψ}) (ρ (vecMulVec v φ)) := by
  first | exact @GlobalTheory.TorFin.intMod_vecMulVec_row | exact GlobalTheory.TorFin.intMod_vecMulVec_row | (intros; apply GlobalTheory.TorFin.intMod_vecMulVec_row <;> assumption)
end _root_.GlobalTheory.T

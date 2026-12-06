-- Prove2me | solution 1 for GlobalTheory.T.integral_module_rank_one_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:58:16.52324+00:00
-- url     : https://prove2.me/submissions/1d9e9b87-4ca0-4259-932a-095343512843

import Mathlib
import Definitions.hex_dc.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneLeft
import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneLeftStatement
import Theorems.hex_9b.hex_18.Thm_GlobalTheory_rho_vecMulVec_isIntMod_invAlg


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
theorem _root_.solution : ∀ (n : ℕ) (A : Type) [Ring A] [Algebra ℂ A] (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A), IsLieRep ρ → ∀ v φ : Fin n → ℂ, φ ⬝ᵥ v = 1 → IsIntMod (invAlg ρ) (leftIdl ρ {Y | ∃ u, φ ⬝ᵥ u = 0 ∧ Y = vecMulVec u φ}) (ρ (vecMulVec v φ)) := by
  first | exact @GlobalTheory.rho_vecMulVec_isIntMod_invAlg | exact GlobalTheory.rho_vecMulVec_isIntMod_invAlg | (intros; apply GlobalTheory.rho_vecMulVec_isIntMod_invAlg <;> assumption)
end _root_.GlobalTheory.T

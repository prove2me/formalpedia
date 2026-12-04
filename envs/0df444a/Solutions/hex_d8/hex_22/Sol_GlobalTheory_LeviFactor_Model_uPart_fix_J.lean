-- Prove2me | solution 1 for GlobalTheory.LeviFactor.Model.uPart_fix_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:20:15.948354+00:00
-- url     : https://prove2.me/submissions/640e4c7e-d0d6-473e-99f2-8276cbb76034

import Mathlib
import Definitions.hex_2b.hex_33.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_UPartBot
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_RealInd_inv_mul_Jm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.RealInd GlobalTheory.FlagMeas.Model
open GlobalTheory GlobalTheory.LeviFactor GlobalTheory.LeviFactor.Model
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}
namespace GlobalTheory.LeviFactor.Model
theorem _root_.solution {L : Submodule ℂ (Fin n → ℂ)} {g : UJ ε} (hg : g ∈ uPart ε L) {y : Fin n → ℂ} (hy : y ∈ L) :
    uMat g *ᵥ (Jm ε *ᵥ y) = Jm ε *ᵥ y := by
  have h := inv_mul_Jm (ε := ε) g⁻¹
  rw [inv_inv] at h
  rw [mulVec_mulVec, h, ← mulVec_mulVec, (((uPart ε L).inv_mem hg) y hy).2]
end GlobalTheory.LeviFactor.Model

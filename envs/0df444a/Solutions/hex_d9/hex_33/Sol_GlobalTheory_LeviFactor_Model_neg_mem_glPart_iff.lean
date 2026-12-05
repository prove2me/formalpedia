-- Prove2me | solution 1 for GlobalTheory.LeviFactor.Model.neg_mem_glPart_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:48:58.516017+00:00
-- url     : https://prove2.me/submissions/0b89d3ea-84e2-4754-aca1-b11f83d2442e

import Mathlib
import Definitions.hex_2b.hex_33.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_UPartBot
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Theorems.hex_85.hex_9c.Thm_GlobalTheory_LeviFactor_Model_uMat_neg
import Theorems.hex_cb.hex_16.Thm_GlobalTheory_LeviFactor_Model_neg_mem_leviOne
import Theorems.hex_25.hex_00.Thm_GlobalTheory_IsSaturatedSubmodule_smul_mem_iff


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
theorem _root_.solution : neg ε ∈ glPart ε W ↔
    ∀ y : Fin n → ℂ, (∀ z ∈ W (Fin.last a), star z ⬝ᵥ (Jm ε *ᵥ y) = 0) → y ∈ W (Fin.last a) := by
  have e : ∀ y : Fin n → ℂ, uMat (neg ε) *ᵥ y - y = (-2 : ℂ) • y := fun y => by
    rw [uMat_neg, neg_mulVec, one_mulVec]; module
  refine ⟨fun h y hy => ?_, fun h => ⟨neg_mem_leviOne, fun y hy => e y ▸ (W _).smul_mem _ (h y hy)⟩⟩
  have := h.2 y hy
  rwa [e, Submodule.smul_mem_iff _ (by norm_num)] at this
end GlobalTheory.LeviFactor.Model

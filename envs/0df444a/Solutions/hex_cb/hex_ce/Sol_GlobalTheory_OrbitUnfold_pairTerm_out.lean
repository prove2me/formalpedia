-- Prove2me | solution 1 for GlobalTheory.OrbitUnfold.pairTerm_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:08:42.809549+00:00
-- url     : https://prove2.me/submissions/c8a738e6-2f1d-4f62-8afe-f4b6602e425f

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEqCentralizer
import Theorems.hex_8b.hex_93.Thm_GlobalTheory_OrbitUnfold_pairTerm_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OrbitUnfold
open ConjSelf
variable {Γ Y : Type} [Group Γ] [MulAction Γ Y]
namespace GlobalTheory.OrbitUnfold
theorem _root_.solution (F : Y → Γ → ℂ) (hF : ∀ (η : Γ) (y : Y) (γ : Γ), F (η • y) (η * γ * η⁻¹) = F y γ)
    (p : Y × ConjSelf Γ) :
    pairTerm F (Quotient.out (Quotient.mk (MulAction.orbitRel Γ (Y × ConjSelf Γ)) p)) = pairTerm F p := by
  obtain ⟨η, hη⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel Γ (Y × ConjSelf Γ)) p))
  rw [← hη]
  exact pairTerm_smul F hF η p
end GlobalTheory.OrbitUnfold

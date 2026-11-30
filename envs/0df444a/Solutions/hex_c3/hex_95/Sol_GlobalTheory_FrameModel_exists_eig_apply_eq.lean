-- Prove2me | solution 1 for GlobalTheory.FrameModel.exists_eig_apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:13:08.358658+00:00
-- url     : https://prove2.me/submissions/5b086484-5ce3-4b46-b5d1-64a875bac9da

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
import Theorems.hex_1a.hex_26.Thm_GlobalTheory_FrameModel_mem_eig_iff_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.FrameModel
theorem _root_.solution (hv : v.Integers O) {Λ : Type} [CommRing Λ] {h N : ℕ}
    (ρ : Λ → Matrix (Fin h) (Fin h) O) (Φ : (Fin h → C) ≃ₗ[C] ((Λ →+* O) → Fin N → C))
    (hΦ : ∀ l z σ, Φ ((ρ l).map (algebraMap O C) *ᵥ z) σ = algebraMap O C (σ l) • Φ z σ)
    (τ : Λ →+* O) (w : Fin N → C) : ∃ x ∈ eig C ρ τ, Φ x τ = w := by
  classical
  refine ⟨Φ.symm (Pi.single τ w), ?_, by rw [Φ.apply_symm_apply, Pi.single_eq_same]⟩
  rw [mem_eig_iff_support v hv ρ Φ hΦ]
  intro s hs
  rw [Φ.apply_symm_apply, Pi.single_eq_of_ne hs]
end GlobalTheory.FrameModel

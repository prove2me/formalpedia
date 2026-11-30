-- Prove2me | solution 1 for GlobalTheory.TorsionForm.HorChain.hor_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:47:37.937517+00:00
-- url     : https://prove2.me/submissions/b903b53e-89df-47c3-af86-c0210c67ea3c

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_78.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftPullback
import Theorems.hex_0f.hex_81.Thm_GlobalTheory_TorsionForm_HorChain_per_differentiableAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.HorChain
namespace GlobalTheory.TorsionForm.HorChain
theorem _root_.solution {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
    [NormedSpace ℂ E'] {g : ℕ} (τ : E → Matrix (Fin g) (Fin g) ℂ) (φ : E' → E) (P : Pt E' g) (v : E')
    (hφ : DifferentiableAt ℂ φ P.1) (hτ : ∀ i j, DifferentiableAt ℂ (fun b => τ b i j) (φ P.1)) :
    hor (τ ∘ φ) P v = (v, (hor τ (φ P.1, P.2) (fderiv ℂ φ P.1 v)).2) := by
  simp only [hor]
  congr 1
  have hf : flat (τ ∘ φ) P = flat τ (φ P.1, P.2) := rfl
  rw [hf]
  have h := per_differentiableAt τ (flat τ (φ P.1, P.2)) (φ P.1) hτ
  have := fderiv_comp (x := P.1) h hφ
  rw [show (fun b => per ((τ ∘ φ) b) (flat τ (φ P.1, P.2))) =
      (fun c => per (τ c) (flat τ (φ P.1, P.2))) ∘ φ from rfl, this]
  rfl
end GlobalTheory.TorsionForm.HorChain

-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.fderiv_baseChange_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:23:45.520124+00:00
-- url     : https://prove2.me/submissions/4a232a7a-9596-45a4-921c-a8907b02e823

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10D01PullbackHolomorphic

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution {E E' W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℕ}
    (φ : E' → E) (F : Pt E g → W) (P w : Pt E' g) (hφ : DifferentiableAt ℂ φ P.1)
    (hF : DifferentiableAt ℝ F (φ P.1, P.2)) :
    fderiv ℝ (fun Q : Pt E' g => F (φ Q.1, Q.2)) P w =
      fderiv ℝ F (φ P.1, P.2) (fderiv ℂ φ P.1 w.1, w.2) := by
  have hψ : HasFDerivAt (fun Q : Pt E' g => (φ Q.1, Q.2))
      ((((fderiv ℂ φ P.1).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ E' (Fin g → ℂ))).prod
        (ContinuousLinearMap.snd ℝ E' (Fin g → ℂ))) P := by
    refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
    exact (hφ.hasFDerivAt.restrictScalars ℝ).comp P hasFDerivAt_fst
  have h := (hF.hasFDerivAt.comp P hψ).fderiv
  rw [show (fun Q : Pt E' g => F (φ Q.1, Q.2)) = F ∘ (fun Q : Pt E' g => (φ Q.1, Q.2)) from rfl, h]
  rfl
end GlobalTheory.TorsionForm.Pullback

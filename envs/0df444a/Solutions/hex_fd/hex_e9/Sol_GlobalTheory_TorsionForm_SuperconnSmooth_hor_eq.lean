-- Prove2me | solution 1 for GlobalTheory.TorsionForm.SuperconnSmooth.hor_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:20:20.119461+00:00
-- url     : https://prove2.me/submissions/aa01a79f-e0cd-4795-bec7-f4ba6fcef8e7

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ}
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.TorsionForm.SuperconnSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) {P : Pt E g} (hP : P ∈ cov B g) (v : E) :
    hor τ P v = (v, fun i => ∑ j, (flat τ P (Sum.inl j) : ℂ) * fderiv ℂ (fun b => τ b j i) P.1 v) := by
  have hd : ∀ i j, DifferentiableAt ℂ (fun b => τ b i j) P.1 := fun i j =>
    (hτ.2.1 i j).differentiableAt (hτ.1.mem_nhds hP.1)
  have hF : HasFDerivAt (fun b => per (τ b) (flat τ P))
      (ContinuousLinearMap.pi fun i => ∑ j, (flat τ P (Sum.inl j) : ℂ) • fderiv ℂ (fun b => τ b j i) P.1)
      P.1 := by
    refine hasFDerivAt_pi.2 fun i => ?_
    have := (HasFDerivAt.sum (u := Finset.univ) fun j _ =>
      ((hd j i).hasFDerivAt.const_mul (flat τ P (Sum.inl j) : ℂ))).add_const (flat τ P (Sum.inr i) : ℂ)
    convert this using 1
    · ext w
      simp [per, Matrix.vecMul, dotProduct]
  simp only [hor, hF.fderiv]
  ext i
  · rfl
  · simp
end GlobalTheory.TorsionForm.SuperconnSmooth

-- Prove2me | solution 1 for GlobalTheory.FlatClosed.contDiffAt_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:40.902996+00:00
-- url     : https://prove2.me/submissions/498f0af0-120a-4ece-ab6d-4b63a74de308

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
import Theorems.hex_83.hex_8e.Thm_GlobalTheory_FlatClosed_contDiffAt_inv
import Theorems.hex_2f.hex_8f.Thm_GlobalTheory_SCV_contDiffOn_of_differentiableOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FlatClosed
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
namespace GlobalTheory.FlatClosed
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ)
    {P : Pt E g} (hP : P ∈ cov B g) : ContDiffAt ℝ ∞ (flat τ) P := by
  have hb : P.1 ∈ B := hP.1
  have hent : ∀ i j, ContDiffAt ℝ ∞ (fun Q : Pt E g => τ Q.1 i j) P := fun i j =>
    (((GlobalTheory.SCV.contDiffOn_of_differentiableOn hτ.1 (hτ.2.1 i j) ∞).contDiffAt
      (hτ.1.mem_nhds hb)).restrict_scalars ℝ).comp P contDiffAt_fst
  have him : ∀ i j, ContDiffAt ℝ ∞ (fun Q : Pt E g => ((τ Q.1).map Complex.im) i j) P :=
    fun i j => (Complex.imCLM.contDiff.contDiffAt).comp P (hent i j)
  have hre : ∀ i j, ContDiffAt ℝ ∞ (fun Q : Pt E g => ((τ Q.1).map Complex.re) i j) P :=
    fun i j => (Complex.reCLM.contDiff.contDiffAt).comp P (hent i j)
  have hdet : ((τ P.1).map Complex.im).det ≠ 0 := (hτ.2.2 _ hb).2.det_pos.ne'
  have hinv := contDiffAt_inv him hdet
  have hzi : ∀ k, ContDiffAt ℝ ∞ (fun Q : Pt E g => (Q.2 k).im) P := fun k =>
    (Complex.imCLM.contDiff.comp ((contDiff_apply ℝ ℂ k).comp contDiff_snd)).contDiffAt
  have hzr : ∀ k, ContDiffAt ℝ ∞ (fun Q : Pt E g => (Q.2 k).re) P := fun k =>
    (Complex.reCLM.contDiff.comp ((contDiff_apply ℝ ℂ k).comp contDiff_snd)).contDiffAt
  have hp : ∀ i, ContDiffAt ℝ ∞ (fun Q : Pt E g =>
      ∑ k, (Q.2 k).im * ((τ Q.1).map Complex.im)⁻¹ k i) P := fun i =>
    ContDiffAt.sum fun k _ => (hzi k).mul (hinv k i)
  rw [contDiffAt_pi]
  rintro (i | i)
  · simpa [flat, flatOf, Matrix.vecMul, dotProduct] using hp i
  · have hprod : ∀ a b, ContDiffAt ℝ ∞ (fun Q : Pt E g =>
        (((τ Q.1).map Complex.im)⁻¹ * (τ Q.1).map Complex.re) a b) P := fun a b => by
      simp only [Matrix.mul_apply]
      exact ContDiffAt.sum fun l _ => (hinv a l).mul (hre l b)
    have : ContDiffAt ℝ ∞ (fun Q : Pt E g => (Q.2 i).re -
        ∑ k, (Q.2 k).im * (((τ Q.1).map Complex.im)⁻¹ * (τ Q.1).map Complex.re) k i) P :=
      (hzr i).sub (ContDiffAt.sum fun k _ => (hzi k).mul (hprod k i))
    simpa [flat, flatOf, Matrix.vecMul, dotProduct] using this
end GlobalTheory.FlatClosed

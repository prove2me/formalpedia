-- Prove2me | solution 1 for GlobalTheory.TorsionForm.ConnSmooth.connForm_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:48:50.919064+00:00
-- url     : https://prove2.me/submissions/28d3060d-a4c4-4302-b87f-ca0400950e5f

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
import Theorems.hex_da.hex_c6.Thm_GlobalTheory_TorsionForm_ConnSmooth_contDiffOn_inv_apply
import Theorems.hex_94.hex_a0.Thm_GlobalTheory_FlatSmooth_analyticOnNhd_of_differentiableOn
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul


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
open GlobalTheory.TorsionForm.ConnSmooth
namespace GlobalTheory.TorsionForm.ConnSmooth
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ s (cov B g) → ∀ v : E, ContDiffOn ℝ ∞ (fun Q : Pt E g => connForm τ Q.1 v (s Q)) (cov B g) := by
  intro E _ _ _ g n B τ s hτ hs v
  obtain ⟨hB, hhol, hsieg⟩ := hτ
  have him : ∀ a e, ContDiffOn ℝ ∞ (fun b => imPart τ b a e) B := by
    intro a e
    have h0 : ContDiffOn ℂ ∞ (fun b => τ b a e) B :=
      (GlobalTheory.FlatSmooth.analyticOnNhd_of_differentiableOn hB (hhol a e)).contDiffOn hB.uniqueDiffOn
    have h1 : ContDiffOn ℝ ∞ (fun b => τ b a e) B := h0.restrict_scalars ℝ
    have h2 : ContDiffOn ℝ ∞ (fun b => ((τ b a e).im : ℂ)) B :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (Complex.imCLM.contDiff.comp_contDiffOn h1)
    simpa [imPart] using h2
  have hd01 : ∀ a e, ContDiffOn ℝ ∞ (fun b => d01 (fun b' => imPart τ b' a e) b v) B := by
    intro a e
    have hf := (him a e).fderiv_of_isOpen (m := ∞) hB (by simp)
    have hA := hf.clm_apply (contDiffOn_const (c := v))
    have hB := hf.clm_apply (contDiffOn_const (c := Complex.I • v))
    unfold d01
    exact (contDiffOn_const (c := (1 / 2 : ℂ))).smul (hA.add ((contDiffOn_const (c := Complex.I)).smul hB))
  have hdet : ∀ b ∈ B, (imPart τ b).det ≠ 0 := by
    intro b hb
    have hp : ((τ b).map Complex.im).PosDef := (hsieg b hb).2
    rw [show imPart τ b = Complex.ofRealHom.mapMatrix ((τ b).map Complex.im) from by
      ext; simp [imPart], ← RingHom.map_det]
    exact Complex.ofReal_ne_zero.2 hp.det_pos.ne'
  have hinv := contDiffOn_inv_apply him hdet
  have hcoef : ∀ a c, ContDiffOn ℝ ∞ (fun b => ((Matrix.of fun a e =>
      d01 (fun b' => imPart τ b' a e) b v) * (imPart τ b)⁻¹) a c) B := by
    intro a c
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact ContDiffOn.sum fun k _ => (hd01 a k).mul (hinv k c)
  have hfst : MapsTo Prod.fst (cov B g) B := fun Q hQ => hQ.1
  have hc : ∀ T, ContDiffOn ℝ ∞ (fun Q => s Q T) (cov B g) := fun T => contDiffOn_pi.1 hs T
  have hwc : ∀ a c, ContDiffOn ℝ ∞ (fun Q => wedge (dzb n c) (contr (dzb n a) (s Q))) (cov B g) := by
    intro a c
    refine contDiffOn_pi.2 fun S => ?_
    unfold wedge contr
    by_cases h1 : dzb n c ∈ S <;> by_cases h2 : dzb n a ∈ S.erase (dzb n c) <;>
      simp only [h1, h2, if_true, if_false] <;>
      first | exact contDiffOn_const | exact contDiffOn_const.mul (contDiffOn_const.mul (hc _))
  unfold connForm
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun c _ =>
    ((hcoef a c).comp contDiffOn_fst hfst).smul (hwc a c)
end GlobalTheory.TorsionForm.ConnSmooth

-- Prove2me | solution 1 for GlobalTheory.SqIsoIsom.ddc_comp_clm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:54:18.622003+00:00
-- url     : https://prove2.me/submissions/48f17435-d58a-49cc-a21b-11d23b93af3e

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicSmoothOnOpenStatement
import Definitions.hex_0f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicPluriharmonicStatement
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubical
import Theorems.hex_21.hex_fd.Thm_GlobalTheory_SqIsoIsom_du_at
import Theorems.hex_40.hex_b3.Thm_GlobalTheory_SqIsoIsom_dd_apply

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
noncomputable section
open GlobalTheory GlobalTheory.SqIsoIsom
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.SqIsoIsom
theorem _root_.solution {s : Set (Pt E g)} {u : Pt E g → ℝ} (L : Pt E g →L[ℝ] Pt E g)
    (hLI : ∀ x, L (Complex.I • x) = Complex.I • L x) (hs : IsOpen s)
    (hmap : Set.MapsTo L s s) (hu : ContDiffOn ℝ 2 u s) :
    ∀ P ∈ s, ∀ v w : Pt E g, ddc (fun Q => u (L Q)) P v w = ddc u (L P) (L v) (L w) := by
  intro P hP v w
  have key : ∀ x, (fun Q => fderiv ℝ (fun Q => u (L Q)) Q (Complex.I • x)) =ᶠ[nhds P]
      fun Q => fderiv ℝ u (L Q) (Complex.I • L x) := by
    intro x
    filter_upwards [hs.mem_nhds hP] with Q hQ
    have hd : HasFDerivAt (fun Q => u (L Q)) ((fderiv ℝ u (L Q)).comp L) Q :=
      (du_at hu hs (hmap hQ)).hasFDerivAt.comp Q L.hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, hLI]
  have e : ∀ x y, fderiv ℝ (fun Q => fderiv ℝ (fun Q => u (L Q)) Q (Complex.I • x)) P y =
      fderiv ℝ (fun R => fderiv ℝ u R (Complex.I • L x)) (L P) (L y) := by
    intro x y
    rw [(key x).fderiv_eq]
    have hd : HasFDerivAt (fun Q => fderiv ℝ u (L Q) (Complex.I • L x))
        ((fderiv ℝ (fun R => fderiv ℝ u R (Complex.I • L x)) (L P)).comp L) P :=
      (dd_apply hu hs (hmap hP) _).hasFDerivAt.comp P L.hasFDerivAt
    rw [hd.fderiv]
    rfl
  simp only [ddc, e]
end GlobalTheory.SqIsoIsom

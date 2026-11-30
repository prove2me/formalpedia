-- Prove2me | solution 1 for GlobalTheory.ReframeSmooth.reframe_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:44.345799+00:00
-- url     : https://prove2.me/submissions/badd1812-e5e5-4beb-88ac-b62b901e2c37

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_8f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReframe
import Theorems.hex_55.hex_c9.Thm_GlobalTheory_ReframeSmooth_contDiffOn_inv_cplx
import Theorems.hex_e8.hex_99.Thm_GlobalTheory_FlatSmooth_contDiffOn_tau
import Theorems.hex_6a.hex_25.Thm_GlobalTheory_SiegelAction_den_isUnit_of_isPeriodMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ReframeSmooth
namespace GlobalTheory.ReframeSmooth
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g), IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) → ContDiffOn ℝ ∞ (reframe τ γ) (cov B g) := by
  intro E _ _ _ g B τ γ hτ hγ
  have hU := GlobalTheory.SiegelAction.den_isUnit_of_isPeriodMap B τ γ hγ
  have hden : ∀ k l, ContDiffOn ℝ ∞ (fun P : Pt E g => den γ (τ P.1) k l) (cov B g) := by
    intro k l
    simp only [den, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    exact (ContDiffOn.sum fun m _ => contDiffOn_const.mul (GlobalTheory.FlatSmooth.contDiffOn_tau hτ m l)).add
      contDiffOn_const
  have hent : ∀ i j, ContDiffOn ℝ ∞ (fun P : Pt E g => (den γ (τ P.1))⁻¹ i j) (cov B g) :=
    contDiffOn_inv_cplx hden fun P hP =>
      ((Matrix.isUnit_iff_isUnit_det _).1 (hU P.1 hP.1)).ne_zero
  refine contDiffOn_fst.prodMk (contDiffOn_pi.2 fun j => ?_)
  simp only [reframe, Matrix.vecMul, dotProduct]
  refine ContDiffOn.sum fun i _ => ContDiffOn.mul ?_ (hent i j)
  exact ((contDiff_apply ℝ ℂ i).comp contDiff_snd).contDiffOn
end GlobalTheory.ReframeSmooth

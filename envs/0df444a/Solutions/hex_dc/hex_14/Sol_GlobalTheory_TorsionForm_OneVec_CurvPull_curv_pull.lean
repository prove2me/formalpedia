-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.curv_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:33:35.107504+00:00
-- url     : https://prove2.me/submissions/06c130e1-0515-4dbf-8f84-0709a3da826f

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_33.hex_8a.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_epsS_mul_self
import Theorems.hex_38.hex_0a.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_superconn_comp
import Theorems.hex_f2.hex_03.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_pull_dt
import Theorems.hex_7b.hex_05.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_pull_dtb
import Theorems.hex_70.hex_21.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_pull_dzb
import Theorems.hex_85.hex_ee.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_pull_contr
import Theorems.hex_40.hex_aa.Thm_GlobalTheory_SuperconnDiff_superconn_differentiableAt
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.CurvPull
namespace GlobalTheory.TorsionForm.OneVec.CurvPull
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ} {h : Pt E g → ℝ}, IsDatum B τ M j h → ∀ (β : Fin n → E) (a : Fin n → ℂ) {b : E}, b ∈ B → ∀ (S : Finset (Fin (1 + 1))) (G : (Fin g → ℂ) → Ext (n + n + g)), ContDiff ℝ ∞ G → ∀ (u : ℝ) (z : Fin g → ℂ), curv τ h ![∑ i, a i • β i] b u (fun y => lamL S (pullFullL a (G y))) z = lamL S (pullFullL a (curv τ h β b u G z)) := by
  intro E _ _ _ g n B τ M j h hD β a b hb S G hG u z
  have key : ∀ (c : ℂ) (s : Pt E g → Ext (n + n + g)) (P : Pt E g), DifferentiableAt ℝ s P →
      superconn τ h ![∑ i, a i • β i] u (fun Q => (c • (lamL S).comp (pullFullL a)) (s Q)) P =
        epsS S • (c • (lamL S).comp (pullFullL a)) (superconn τ h β u s P) := fun c s P hs =>
    superconn_comp τ h β a _ (epsS S) (epsS_mul_self S) (pull_dt a S c) (pull_dtb a S c)
      (pull_dzb a S c) (pull_contr a S c) u s P hs
  have hG' : ∀ P : Pt E g, DifferentiableAt ℝ (fun P : Pt E g => G P.2) P := fun P =>
    (hG.differentiable (by simp)).differentiableAt.comp P differentiableAt_snd
  have inner : (superconn τ h ![∑ i, a i • β i] u fun P => lamL S (pullFullL a (G P.2))) =
      fun P => (epsS S • (lamL S).comp (pullFullL a)) (superconn τ h β u (fun P => G P.2) P) := by
    funext P
    have := key 1 (fun P => G P.2) P (hG' P)
    simpa using this
  unfold curv
  rw [inner, key (epsS S) _ (b, z) (GlobalTheory.SuperconnDiff.superconn_differentiableAt hD β hb G hG u z)]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_smul,
    epsS_mul_self, one_smul]
end GlobalTheory.TorsionForm.OneVec.CurvPull

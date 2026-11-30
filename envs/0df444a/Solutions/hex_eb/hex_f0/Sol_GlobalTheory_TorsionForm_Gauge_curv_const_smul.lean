-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.curv_const_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:45:40.562714+00:00
-- url     : https://prove2.me/submissions/1c5bff9e-865d-4fe1-b3e2-8be7c28178b7

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_5c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOnStatement
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometryStatement
import Definitions.hex_d2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmulStatement
import Definitions.hex_f3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGaugeStatement
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnConstSmul
import Theorems.hex_7b.hex_d1.Thm_GlobalTheory_TorsionForm_Gauge_superconn_const_smul
import Theorems.hex_23.hex_9a.Thm_GlobalTheory_T_superconnection_contDiffOn
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm.Gauge
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {h : Pt E g → ℝ}
    (hτ : IsPeriodMap B τ) (hh : ContDiffOn ℝ ∞ h (cov B g)) (hh0 : ∀ P ∈ cov B g, 0 < h P)
    (β : Fin n → E) (u : ℝ) {b : E} (hb : b ∈ B) {f : (Fin g → ℂ) → Ext (n + n + g)}
    (hf : ContDiff ℝ ∞ f) (c : ℂ) (z : Fin g → ℂ) :
    curv τ h β b u (fun y => c • f y) z = c • curv τ h β b u f z := by
  have hcov : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  have hP : ((b, z) : Pt E g) ∈ cov B g := ⟨hb, trivial⟩
  have hS : ContDiff ℝ ∞ (fun P : Pt E g => f P.2) := hf.comp contDiff_snd
  have e : superconn τ h β u (fun P : Pt E g => c • f P.2) =
      fun Q => c • superconn τ h β u (fun P : Pt E g => f P.2) Q :=
    funext fun Q => superconn_const_smul τ h β u ((hS.differentiable (by simp)) Q) c
  unfold curv
  rw [e]
  exact superconn_const_smul τ h β u
    (((GlobalTheory.T.superconnection_contDiffOn E g n B τ h β u _ hτ hh hh0 hS.contDiffOn).differentiableOn (by simp) _ hP).differentiableAt
      (hcov.mem_nhds hP)) c
end GlobalTheory.TorsionForm.Gauge

-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.flatAcyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:24:14.887917+00:00
-- url     : https://prove2.me/submissions/70be889f-b788-4cd6-8b78-c5f7898cdcfa

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_5d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperatorStatement
import Definitions.hex_ec.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatChernLogHessianStatement
import Definitions.hex_f3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicSectionLaplacianStatement
import Definitions.hex_25.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSectionPeriodicityStatement
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelImagInverseIdentityStatement
import Definitions.hex_1d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicMetricSectionBoundStatement
import Definitions.hex_04.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAcyclic
import Theorems.hex_25.hex_85.Thm_GlobalTheory_T_dbar_adjoint_fibre_operator
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_T_dbar_section_periodicity
import Theorems.hex_45.hex_d3.Thm_GlobalTheory_T_flat_chern_log_hessian
import Theorems.hex_3b.hex_eb.Thm_GlobalTheory_T_harmonic_section_laplacian
import Theorems.hex_59.hex_a7.Thm_GlobalTheory_T_periodic_metric_section_bound
import Theorems.hex_55.hex_86.Thm_GlobalTheory_T_siegel_imag_inverse_identity
import Theorems.hex_4a.hex_cd.Thm_GlobalTheory_TorsionForm_FlatAcyc_DbarAdjSq_contrL_apply
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution : FlatAcyclic := by
  intro E _ _ _ g B τ M j h hD hC b hb f hf hharm z I hI
  obtain ⟨hτ, hM, hj, hh⟩ := hD
  have hcov : ∀ z' : Fin g → ℂ, (b, z') ∈ cov B g := fun z' => ⟨hb, Set.mem_univ _⟩
  have hHs : ContDiff ℝ ∞ (fun z' : Fin g → ℂ => h (b, z')) :=
    hh.1.comp_contDiff (contDiff_prodMk_right b) hcov
  have hHpos : ∀ z' : Fin g → ℂ, 0 < h (b, z') := fun z' => hh.2.1 _ (hcov z')
  have hdiffh : ∀ z' : Fin g → ℂ, DifferentiableAt ℝ h (b, z') := fun z' =>
    (hh.1.contDiffAt ((hτ.1.prod isOpen_univ).mem_nhds (hcov z'))).differentiableAt (by simp)
  have hfd : Differentiable ℝ f := hf.1.differentiable (by simp)
  have h1 : ∀ z', fibreOp ((2 : ℂ) • imPart τ b) (fun z' => (Real.log (h (b, z')) : ℂ)) f z' = 0 :=
    fun z' => by rw [← GlobalTheory.T.dbar_adjoint_fibre_operator τ h b z' f hfd (hdiffh z') (hHpos z')]; exact hharm z'
  have hψs : ContDiff ℝ 2 (fun z' => (Real.log (h (b, z')) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (hHs.log fun z' => (hHpos z').ne')).of_le (WithTop.coe_le_coe.2 le_top)
  have h3 := GlobalTheory.T.harmonic_section_laplacian _ _ (GlobalTheory.T.siegel_imag_inverse_identity (τ b) (hτ.2.2 b hb)) _ hψs
    (GlobalTheory.T.flat_chern_log_hessian hτ hh.1 hh.2.1 hC hb) f (hf.1.of_le (WithTop.coe_le_coe.2 le_top)) h1
  have hI' : (0 : ℝ) < I.card := by
    exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hI)
  refine GlobalTheory.T.periodic_metric_section_bound (τ b) (hτ.2.2 b hb) M hM (fun z' => h (b, z')) hHs hHpos
    (fun z' => f z' I) ((contDiff_apply ℝ ℂ I).comp hf.1) (fun l z' => j l (b, z')) ?_ ?_ ?_
    (2 * π * I.card) (by positivity) ?_ z
  · intro l hl z'
    have := congrFun (hf.2 l hl z') I
    simpa using this
  · intro l hl z' c
    exact GlobalTheory.T.dbar_section_periodicity hτ.1 hj hb f hf l hl z' c I
  · intro l hl z'
    exact hh.2.2 l hl (b, z') (hcov z')
  · intro z'
    have := h3 z' I
    push_cast
    exact this
end GlobalTheory.TorsionForm.FlatAcyc

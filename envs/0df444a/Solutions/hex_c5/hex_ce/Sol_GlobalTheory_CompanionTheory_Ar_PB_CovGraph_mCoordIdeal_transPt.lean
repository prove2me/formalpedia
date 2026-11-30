-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovGraph.mCoordIdeal_transPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:24:08.636131+00:00
-- url     : https://prove2.me/submissions/83a36ef4-9042-4d0c-80ae-aede635d7f1e

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Theorems.hex_8f.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_GenIdeal_mCoordIdeal_eq
import Theorems.hex_22.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_GenIdeal_exists_scale
import Theorems.hex_fd.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_transPt_base
import Theorems.hex_54.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_transPt_step
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
noncomputable section
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal
namespace GlobalTheory.CompanionTheory.Ar.PB.CovGraph
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Φ' : Type) [Field Φ'] (y' : (Σ k, ι' k) → Φ') (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M), mCoordIdeal (transPt Cv) = mCoordIdeal y := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M K' _ ι' _ Φ' _ y' M' Cv
  obtain ⟨B, hB, hind⟩ := M.g_indep
  obtain ⟨B', hB', hind'⟩ := M'.g_indep
  let ev : MvPolynomial (LowIdx Ψ N j) M.Ω →ₐ[M.Ω] Φ := aeval fun q => (M.g q.1.1 * B q.1.1) q.1.2.1 q.1.2.2
  let ev₀ : MvPolynomial (LowIdx Ψ N j) M'.Ω →ₐ[M'.Ω] Φ' := aeval fun q => (M'.g q.1.1 * B' q.1.1) q.1.2.1 q.1.2.2
  let ev' : MvPolynomial (LowIdx Ψ N j) M.Ω →+* Φ' := ev₀.toRingHom.comp (MvPolynomial.map Cv.φ)
  have hev' : Function.Injective ev' :=
    (show Function.Injective ev₀ from hind').comp (MvPolynomial.map_injective Cv.φ Cv.φ.injective)
  obtain ⟨c, hc, hz⟩ := exists_scale M ev.toRingHom (algebraMap M.Ω Φ) (fun a => aeval_C _ a) M.g B M.g_block hB
    (fun q => aeval_X _ q) y M.y_base M.y_step
  obtain ⟨c', hc', hz'⟩ := exists_scale M ev' ((algebraMap M'.Ω Φ').comp Cv.φ)
    (fun a => by simp [ev', ev₀]) M'.g B' M'.g_block hB' (fun q => by simp [ev', ev₀]) (transPt Cv)
    (transPt_base Cv) (fun p k hp m => transPt_step Cv p k hp m)
  rw [mCoordIdeal_eq ev' hev' _ _ c' hc' hz', mCoordIdeal_eq ev.toRingHom hind _ _ c hc hz]
end GlobalTheory.CompanionTheory.Ar.PB.CovGraph

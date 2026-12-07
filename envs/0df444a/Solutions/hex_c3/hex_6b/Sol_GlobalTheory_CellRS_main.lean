-- Prove2me | solution 1 for GlobalTheory.CellRS.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:52:51.541301+00:00
-- url     : https://prove2.me/submissions/6949c32c-d61c-4fe1-9148-09d7d7438f16

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_f3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTwoBlockEquivStatement
import Definitions.hex_1e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizerStatement
import Definitions.hex_f9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationSwapRight
import Theorems.hex_e9.hex_48.Thm_GlobalTheory_CellRS_cellLemma
import Theorems.hex_c0.hex_7b.Thm_GlobalTheory_CellRS_scalarLemma
import Theorems.hex_c8.hex_f6.Thm_GlobalTheory_CellRS_step_scalar
import Theorems.hex_e3.hex_53.Thm_GlobalTheory_CellRS_isSmooth_rhoM
import Theorems.hex_be.hex_15.Thm_GlobalTheory_CellRS_eq_sizeFirst
import Theorems.hex_83.hex_38.Thm_GlobalTheory_CellRS_entry_eq_one
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_82.Thm_GlobalTheory_CellDetFirst_eq_sizeFirst
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_cols
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.CellRS
namespace GlobalTheory.CellRS
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.GeometricLemmaFiltration → ∀ (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → ∀ (u v : ℕ) (e : Fin (u + v) ⊕ Fin 1 ≃ Fin (u + (v + 1))) (ϖ : kˣ), ∃ (N : ℕ) (S : Fin (N + 1) → Subrepresentation (jac₂ e (prod₂ (detRep (Fin u) χ₁) (detRep (Fin (v + 1)) χ₂)))), Monotone S ∧ S 0 = ⊥ ∧ S (Fin.last N) = ⊤ ∧ ∃ t₀ : Fin N, Nonempty ((subQuot (S t₀.succ) (S t₀.castSucc)).Equiv (extTensor (prod₂ (detRep (Fin u) χ₁) (detRep (Fin v) (χ₂ * absPow k (-(1 / 2))))) (detRep (Fin 1) (χ₂ * absPow k ((v : ℂ) / 2))))) ∧ ∀ t, t ≠ t₀ → ∀ w ∈ (S t.succ).toSubmodule, jac₂ e (prod₂ (detRep (Fin u) χ₁) (detRep (Fin (v + 1)) χ₂)) (1, GeneralLinearGroup.scalar (Fin 1) ϖ) w - (((χ₁ * absPow k (((u : ℂ) - 1) / 2)) ϖ : ℂˣ) : ℂ) • w ∈ (S t.castSucc).toSubmodule := by
  intro k _ _ _ _ hG χ₁ χ₂ h₁ h₂ u v e ϖ
  have H := hG k Bool Bool (Fin (u + (v + 1))) (Two (Fin u) (Fin (v + 1)))
    (Two (Fin (u + v)) (Fin 1)) (two (stdSum rfl)) (two e)
  refine H.elim fun N hN => hN.elim fun b hb => ?_
  have hb2 := hb _ _ (isSmooth_rhoM h₁ h₂ u (v + 1))
  refine hb2.elim fun S hS => ?_
  have hmono := hS.1
  have h0 := hS.2.1
  have hN := hS.2.2.1
  have hcell := hS.2.2.2
  let S' : Fin (N + 1) → Subrepresentation (jac₂ e (prod₂ (detRep (Fin u) χ₁) (detRep (Fin (v + 1)) χ₂))) :=
    fun t => ⟨(S t).toSubmodule, fun g _ hv => (S t).apply_mem_toSubmodule _ hv⟩
  refine ⟨N, S', fun a c hac => hmono hac, ?_, ?_, b.symm (sizeFirst u v), ?_, ?_⟩
  · exact Subrepresentation.ext (show (S 0).toSubmodule = ⊥ from congrArg Subrepresentation.toSubmodule h0)
  · exact Subrepresentation.ext (show (S (Fin.last N)).toSubmodule = ⊤ from congrArg Subrepresentation.toSubmodule hN)
  · have h00 : (b (b.symm (sizeFirst u v))).1 false true = 0 := by
      rw [Equiv.apply_symm_apply]; rfl
    refine (cellLemma χ₁ χ₂ h₁ h₂ u v _ h00).elim fun f hf => hf.elim fun g hg => hg.elim fun Φ => ?_
    refine (hcell (b.symm (sizeFirst u v)) f g).elim fun Ψ => ?_
    exact ⟨(LocGL.compEquiv Ψ (leviTwo k (Fin (u + v)) (Fin 1)).toMonoidHom).trans Φ⟩
  · intro t ht w hw
    have hbt : (b t).1 false true = 1 := by
      refine entry_eq_one _ fun h => ht ?_
      rw [← eq_sizeFirst (b t) h, Equiv.symm_apply_apply]
    refine (hcell t (b t).nonempty_rows.some (b t).nonempty_cols.some).elim fun Ψ => ?_
    exact step_scalar _ (S t.succ) (S t.castSucc) _ Ψ _ _
      (scalarLemma χ₁ χ₂ u v (b t) hbt (b t).nonempty_rows.some (b t).nonempty_cols.some ϖ) w hw
end GlobalTheory.CellRS

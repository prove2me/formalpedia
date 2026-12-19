-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZSegComm.prodIrr_swap_of_isIrreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:09:55.20009+00:00
-- url     : https://prove2.me/submissions/a205d26f-9f98-4807-83a1-8b923f08c884

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_75.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerEquivUpperSwap
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_7d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducible
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_d1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InvTransposeInvTranspose
import Definitions.hex_48.hex_f7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_GKLocal
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Theorems.hex_f1.hex_ab.Thm_P2M_GlobalTheory_CompanionTheory_BZSegComm_ind__swap_equiv_comp_invT_86f50f801e7e
import Theorems.hex_6c.hex_b5.Thm_GlobalTheory_CompanionTheory_BZSegComm_nonempty_comp_invT_equiv_contra
import Theorems.hex_7d.hex_ee.Thm_GlobalTheory_CompanionTheory_BZSegComm_nonempty_extTensor_swap
import Theorems.hex_0f.hex_e0.Thm_P2M_GlobalTheory_CompanionTheory_BZSegComm_nonempty_ind__equiv_multiProd_b60d07e468c3
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_4c.hex_9e.Thm_GlobalTheory_ContraRefl_contra_irreducible_reflexive
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_c6.hex_5f.Thm_GlobalTheory_LocalThetaGL_compact_open_basis
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_a0.hex_aa.Thm_GlobalTheory_CompanionTheory_ContraProd_contra_prodIrr_multiProd

/- Private copy of GlobalTheory.CompanionTheory.BZSegComm.nonempty_ind₂_contra_equiv with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegComm
open Zc.Cos (invT)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZSegComm
private theorem _root_.GlobalTheory.CompanionTheory.BZSegComm.nonempty_ind₂_contra_equiv (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (F : Fin 2 → IrrGL k) {N : ℕ}
    (hd : ∑ a, (F a).1 = N) (h : (F 0).1 + (F 1).1 = N) :
    Nonempty ((ind₂ (stdSum h) (extTensor (contra (F 0).rep) (contra (F 1).rep))).Equiv
      (contra (prodIrr F hd))) := by
  have E₂ := nonempty_ind₂_equiv_multiProd (d := fun a => (F a).1) hd h
    (X := fun a => smoothPart (F a).rep.dual) fun a => contra (F a).rep
  have E₃ := GlobalTheory.CompanionTheory.ContraProd.contra_prodIrr_multiProd hA F hd
  exact E₂.elim fun e₂ => E₃.elim fun e₃ => ⟨e₂.trans e₃⟩
end GlobalTheory.CompanionTheory.BZSegComm
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegComm
open Zc.Cos (invT)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZSegComm
theorem _root_.solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (F G : Fin 2 → IrrGL k)
    (e₀ : G 0 = F 1) (e₁ : G 1 = F 0) {N : ℕ} (hd : ∑ a, (F a).1 = N) (hd' : ∑ a, (G a).1 = N)
    (hX : (prodIrr F hd).IsIrreducible) (hY : (prodIrr G hd').IsIrreducible) :
    Nonempty ((prodIrr F hd).Equiv (prodIrr G hd')) := by
  have h : (F 0).1 + (F 1).1 = N := (Fin.sum_univ_two _).symm.trans hd
  have h' : (G 0).1 + (G 1).1 = N := (Fin.sum_univ_two _).symm.trans hd'
  have h'' : (F 1).1 + (F 0).1 = N := by rw [← e₀, ← e₁]; exact h'
  have E₁ := nonempty_ind₂_equiv_multiProd (d := fun a => (F a).1) hd h fun a => (F a).rep
  have E₂ := nonempty_ind₂_contra_equiv hA G hd' h'
  have E₃ : ∀ (u v : IrrGL k), u = F 1 → v = F 0 → ∀ h₁ : u.1 + v.1 = N,
      Nonempty ((ind₂ (stdSum h'') (extTensor (contra (F 1).rep) (contra (F 0).rep))).Equiv
        (ind₂ (stdSum h₁) (extTensor (contra u.rep) (contra v.rep)))) := by
    rintro _ _ rfl rfl _
    exact ⟨.refl _⟩
  have E₄ := E₃ _ _ e₀ e₁ h'
  have Gx := nonempty_comp_invT_equiv_contra (F 0).rep (hA k _ _ _ (F 0).2.rep.smooth (F 0).2.rep.irr)
    (F 0).2.rep.irr
  have Gy := nonempty_comp_invT_equiv_contra (F 1).rep (hA k _ _ _ (F 1).2.rep.smooth (F 1).2.rep.irr)
    (F 1).2.rep.irr
  have T := nonempty_extTensor_swap (F 0).rep (F 1).rep
  have K := ind₂_swap_equiv_comp_invT (k := k) (stdSum h) (stdSum h'') (extTensor (F 0).rep (F 1).rep)
  have aX := hA k N _ _ (isSmooth_prodIrr _ hd) hX
  have aY := hA k N _ _ (isSmooth_prodIrr _ hd') hY
  have GX := nonempty_comp_invT_equiv_contra (prodIrr F hd) aX hX
  refine (GlobalTheory.ContraRefl.contra_irreducible_reflexive (GL (Fin N) k) (GlobalTheory.LocalThetaGL.compact_open_basis _)
    _ _ _ _ aX aY).2.2 ?_
  exact E₁.elim fun ε₁ => E₂.elim fun ε₂ => E₄.elim fun ε₄ => Gx.elim fun gx => Gy.elim fun gy => T.elim fun t =>
    K.elim fun κ => GX.elim fun gX =>
      ⟨(((compEquiv ε₁ _).trans gX).symm.trans (κ.symm.trans
        ((ind₂Equiv _ (t.trans (extTensorCongr gy gx))).trans ε₄))).trans ε₂⟩
end GlobalTheory.CompanionTheory.BZSegComm
/- File-local marks: they keep these theorems out of the premise index written with the .olean, are not exported and change no statement or proof. -/
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] _root_.GlobalTheory.CompanionTheory.BZSegComm.nonempty_ind₂_contra_equiv
  _root_.solution

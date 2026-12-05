-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_BZSegComm_ind__swap_equiv_comp_invT_86f50f801e7e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:48:24.231969+00:00
-- url     : https://prove2.me/submissions/f7c9b3a6-d7cc-41ec-bb8b-a27f98288a96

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
import Theorems.hex_40.hex_ca.Thm_P2M_GlobalTheory_CompanionTheory_BZSegComm_ind_Lower_equiv_comp_invT_5b88edd45ef8
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_60.hex_52.Thm_GlobalTheory_SmGL_Placing_parInd_jac_placing
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_73.hex_e9.Thm_GlobalTheory_SmGL_SwapBlocks_lower_equiv_upper_swap
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
variable {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.BZSegComm
theorem _root_.solution (e₁ : a ⊕ b ≃ n) (e₂ : b ⊕ a ≃ n)
    (ρ : Representation ℂ (GL a k × GL b k) W) :
    Nonempty ((ind₂ e₂ ((ρ.comp (invTProd k a b)).comp
        (MulEquiv.prodComm : GL b k × GL a k ≃* GL a k × GL b k).toMonoidHom)).Equiv
      ((ind₂ e₁ ρ).comp (invT : GL n k →* GL n k))) := by
  obtain ⟨A⟩ := (GlobalTheory.SmGL.Placing.parInd_jac_placing k Bool n (Two b a) (two e₂)
    (two ((Equiv.sumComm b a).trans e₁)) W).1
    (((ρ.comp (invTProd k a b)).comp
      (MulEquiv.prodComm : GL b k × GL a k ≃* GL a k × GL b k).toMonoidHom).comp
        (leviTwo k b a).symm.toMonoidHom)
  obtain ⟨B⟩ := (GlobalTheory.SmGL.SwapBlocks.lower_equiv_upper_swap k a b n e₁ W).1 (ρ.comp (invTProd k a b))
  obtain ⟨C⟩ := ind₂Lower_equiv_comp_invT e₁ ρ
  exact ⟨(A.trans B.symm).trans C⟩
end GlobalTheory.CompanionTheory.BZSegComm

-- Prove2me | solution 2 for PositivityTheory.Pf1.LDual2.dualMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:19:08.329378+00:00
-- url     : https://prove2.me/submissions/a85b9e7d-5592-4170-b707-f593f60381ca

import Mathlib
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductRepresentationReorderEquiv
import Definitions.hex_43.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiProdCompInvTranspose
import Definitions.hex_85.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCosocleComp
import Definitions.hex_61.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalInvTranspose
import Definitions.hex_40.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistInvTransposeDetChar
import Definitions.hex_4f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContragredientEqInvTransposeClass
import Definitions.hex_b8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrreducibleComp
import Definitions.hex_c2.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SegDualExistsTerms
import Definitions.hex_e0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrecedesOfSegDualPrecedes
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_b1.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_MultiProdCompInvTranspose
import Theorems.hex_57.hex_a3.Thm_PositivityTheory_Pf1_LDual2_dual_nu
import Theorems.hex_b7.hex_61.Thm_PositivityTheory_Pf1_LDual2_isCusp_dual
import Theorems.hex_30.hex_60.Thm_Formalism_HN_DualPolygon_dual_dual
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_40.hex_6e.Thm_GlobalTheory_DualClassTranspose_dualCl_iff
import Theorems.hex_01.hex_a2.Thm_GlobalTheory_DualityMap_dual_dual
import Theorems.hex_af.hex_1f.Thm_GlobalTheory_DualityMap_dual_nu
import Theorems.hex_e1.hex_0a.Thm_GlobalTheory_DualityMap_isCusp_dual
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.JHMult GlobalTheory.TypeTame
noncomputable section
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LDual2
namespace PositivityTheory.Pf1.LDual2
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) : ∃ D : IrrGL k → IrrGL k, (∀ x y, DualCl x y ↔ y = D x) ∧
      (∀ x, D (D x) = x) ∧ (∀ (x : IrrGL k) (s : ℂ), D (x.nu s) = (D x).nu (-s)) ∧
      (∀ x, x.IsCusp → (D x).IsCusp) ∧ (∀ x, (D x).1 = x.1) :=
  ⟨GlobalTheory.DualityMap.dual, fun x y => (GlobalTheory.DualClassTranspose.dualCl_iff k hA x y).trans
    ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, _, h⟩⟩, GlobalTheory.DualityMap.dual_dual, dual_nu, isCusp_dual, fun _ => rfl⟩
end PositivityTheory.Pf1.LDual2

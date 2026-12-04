-- Prove2me | Theorems.hex_41.hex_2e.Thm_PositivityTheory_Pf1_LDual2_isLSeg_dual
-- name    : PositivityTheory.Pf1.LDual2.isLSeg_dual
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:57:42.354469+00:00
-- url     : https://prove2.me/theorems/412e1fc8-1874-53de-b922-918a933307d6
-- title:
--   LDual2: is LSeg dual
-- statement:
--   The LDual2 construction uses the is LSeg dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/MultiProdCompInvTranspose.lean#L93-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/MultiProdCompInvTranspose.lean#L93-L133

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Pf1.LDual2.isLSeg_dual (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (D : IrrGL k → IrrGL k)
    (hD : ∀ x y, DualCl x y ↔ y = D x) (hDD : ∀ x, D (D x) = x)
    (hnu : ∀ (x : IrrGL k) (s : ℂ), D (x.nu s) = (D x).nu (-s)) (hcusp : ∀ x, x.IsCusp → (D x).IsCusp)
    (hdeg : ∀ x, (D x).1 = x.1) (Δ Δ' : Segment k) (x : IrrGL k) (hx : IsLSeg Δ x.rep) (hΔ : SegDual Δ Δ') :
    IsLSeg Δ' (D x).rep := by sorry

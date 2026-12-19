-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.LDual.langlandsDataDualGL_of_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:36:44.914634+00:00
-- url     : https://prove2.me/submissions/070c9491-35bf-4308-b3f0-2baba10fdb4b

import Definitions.hex_f2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsSideRest
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ExistsClassIsLSeg
import Definitions.hex_3f.hex_e1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ExhaustionOfThree
import Definitions.hex_b1.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_MultiProdCompInvTranspose
import Definitions.hex_26.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LanglandsDataDualGLOfCosocle
import Theorems.hex_9a.hex_73.Thm_PositivityTheory_Pf1_LocalLanglands_LDual_lExists_of_cosocle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.LDual
namespace PositivityTheory.Pf1.LocalLanglands.LDual
theorem _root_.solution (hS : GlobalTheory.Published.StandardCosocleGL)
    (hD : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
      (l : List (Segment k)) (x y : IrrGL k), IsL (l : Multiset (Segment k)) x.rep → DualCl x y →
        ∃ l' : List (Segment k), List.Forall₂ SegDual l l' ∧ IsL (l' : Multiset (Segment k)) y.rep) :
    GlobalTheory.Published.LanglandsDataDualGL :=
  fun k _ _ _ _ _ => ⟨lExists_of_cosocle hS k, hD k⟩
end PositivityTheory.Pf1.LocalLanglands.LDual

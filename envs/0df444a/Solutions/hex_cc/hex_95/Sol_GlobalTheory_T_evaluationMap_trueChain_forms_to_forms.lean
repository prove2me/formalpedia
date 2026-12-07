-- Prove2me | solution 1 for GlobalTheory.T.evaluationMap_trueChain_forms_to_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:30:54.78171+00:00
-- url     : https://prove2.me/submissions/ba6c0f6b-31ba-406e-b6a2-16d5bd066c40

import Mathlib
import Definitions.hex_82.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvaluationMapTrueChainFormsToForms
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_a5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvaluationMapTrueChainFormsToFormsStatement
import Theorems.hex_4e.hex_06.Thm_GlobalTheory_PerQ_ptT_forms_built


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l) (u : B.Word) (a : I.ι), (∀ φ ∈ ((I.tw l l0 Z).fm u a).Fi B.R.m, GlobalTheory.PerQ.PtT (I.rec7 l Z) u a φ ∈ ((I.tw l l0 Z).fm u a).ptC) ∧ ((I.rec7 l Z).fm u).SgInterlace := by
  first | exact @GlobalTheory.PerQ.ptT_forms_built | exact GlobalTheory.PerQ.ptT_forms_built | (intros; apply GlobalTheory.PerQ.ptT_forms_built <;> assumption)
end _root_.GlobalTheory.T

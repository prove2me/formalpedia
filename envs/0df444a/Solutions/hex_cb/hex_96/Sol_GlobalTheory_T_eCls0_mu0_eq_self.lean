-- Prove2me | solution 1 for GlobalTheory.T.eCls0_mu0_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:47:06.252804+00:00
-- url     : https://prove2.me/submissions/e841e6a8-fdd0-497a-80f7-2e83d82df287

import Mathlib
import Definitions.hex_2a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassEquivReferenceTupleEqSelf
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_96.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassEquivReferenceTupleEqSelfStatement
import Theorems.hex_3e.hex_c6.Thm_GlobalTheory_Mem_Col2_TC_MuZeroCls_stepZeroClassEquiv_referenceTuple_eq_self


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
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (u : B.Word) (c : (I.stp u I.mu0 0).Cl), I.eCls0 l u I.mu0 c = c := by
  first | exact @GlobalTheory.Mem.Col2.TC.MuZeroCls.stepZeroClassEquiv_referenceTuple_eq_self | exact GlobalTheory.Mem.Col2.TC.MuZeroCls.stepZeroClassEquiv_referenceTuple_eq_self | (intros; apply GlobalTheory.Mem.Col2.TC.MuZeroCls.stepZeroClassEquiv_referenceTuple_eq_self <;> assumption)
end _root_.GlobalTheory.T

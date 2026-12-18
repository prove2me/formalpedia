-- Prove2me | solution 1 for GlobalTheory.PerQ.twistedPointIntegral_of_TC_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:18:42.719823+00:00
-- url     : https://prove2.me/submissions/811cb3af-68c5-4f7b-95f4-2dd84a323662

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
import Definitions.hex_49.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedEvaluationBranchingAllTuplesTrueColumnsStatement
import Definitions.hex_f4.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LowerTwistedCompatibleOfEvaluationBranchingStatement
import Definitions.hex_90.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPointRowAdmissibleTrueColumns
import Theorems.hex_fa.hex_69.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPtTw_lowerTieTwAt_integral
import Theorems.hex_85.hex_5d.Thm_GlobalTheory_T_lowerTwistedCompatible_of_evaluationBranching
import Theorems.hex_cf.hex_ef.Thm_GlobalTheory_T_twistedEvaluation_branching_all_tuples_trueColumns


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
open GlobalTheory GlobalTheory.PerQ
namespace GlobalTheory.PerQ
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l), Formalism.L2.G.Adm2InU.TwistedPointIntegral (I.rec7 l Z) (I.tw l l0 Z) := by
  intro B X I hI l Z l0 u μ _ _
  exact Formalism.MainNotions.DIV.HookProducts.AdmPtTw.lowerTieTwAt_integral
    (GlobalTheory.T.lowerTwistedCompatible_of_evaluationBranching _ _ u μ (GlobalTheory.T.twistedEvaluation_branching_all_tuples_trueColumns I hI l Z l0 u μ))
end GlobalTheory.PerQ

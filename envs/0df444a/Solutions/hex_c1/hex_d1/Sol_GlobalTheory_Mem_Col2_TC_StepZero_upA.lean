-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.StepZero.upA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:34:25.812765+00:00
-- url     : https://prove2.me/submissions/1fd4b6a9-e73f-4f7e-ab37-b929af034ae2

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_76.hex_65.Thm_GlobalTheory_Mem_Col2_TC_StepZero_cl_of_deco
import Theorems.hex_b9.hex_f9.Thm_GlobalTheory_Mem_Col2_TC_StepZero_upA_deco

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (l : I.Laws) (u : B.Word) (a : I.ι)
namespace GlobalTheory.Mem.Col2.TC.StepZero
theorem _root_.solution (v : (I.atIn u a).ST) (c : (I.stp u I.mu0 0).Cl) (x : ((I.atIn u a).A 0).lv v (I.eCls0 l u a c))
    (h1 : ((I.atIn u a).A 0).fv v (I.eCls0 l u a c) x = 1) :
    (I.stp u a 0).cl (I.eCls0 l u a c).1 (((I.atIn u a).A 0).upPt v (I.eCls0 l u a c) x) =
      I.eCls0 l u a ((I.stp u I.mu0 0).cl c.1 (((I.atIn u I.mu0).A 0).upPt v c (eLvA I hOk l u a v c x))) :=
  cl_of_deco hOk u a _ _ _ _ _ (upA_deco I hOk l u a v c x h1)
end GlobalTheory.Mem.Col2.TC.StepZero

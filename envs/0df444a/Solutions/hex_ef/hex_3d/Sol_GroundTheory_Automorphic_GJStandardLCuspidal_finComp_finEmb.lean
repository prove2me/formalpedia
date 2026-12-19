-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.finComp_finEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:30:25.368594+00:00
-- url     : https://prove2.me/submissions/554a8942-8e8b-415d-9b3b-6417acc2c4cc

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_f3.hex_be.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_finEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm AdelicGLn GLnLocal
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardLCuspidal
theorem _root_.solution (y : FiniteAdelicGL K n) : GJStandardL.finComp K n (finEmb K n y) = y :=
  congrArg Prod.snd (prodEquiv_finEmb y)
end GroundTheory.Automorphic.GJStandardLCuspidal

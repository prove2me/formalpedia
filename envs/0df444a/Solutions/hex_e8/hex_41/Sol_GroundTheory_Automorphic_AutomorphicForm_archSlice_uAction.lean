-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.archSlice_uAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:33:22.208176+00:00
-- url     : https://prove2.me/submissions/10159d31-be27-444f-8b6a-b0f5c4555f7a

import Mathlib
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_cc.hex_16.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_LeftTranslate
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_a0.hex_43.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ArchSliceUAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (u : UEnv K n) (φ : archSmooth K n) (g : AdelicGLn.AdelicGL K n) :
    archSlice (uAction u φ : AdelicGLn.AdelicGL K n → ℂ) g =
      ((isExpLieAlgebra K n).rightUAction u (sliceL g φ) : archGroup K n → ℂ) :=
  archSlice_uActFun u φ g
end GroundTheory.Automorphic.AutomorphicForm

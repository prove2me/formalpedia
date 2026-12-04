-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.UnfoldGL.unipOne_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:57:28.746618+00:00
-- url     : https://prove2.me/submissions/383c3398-c3f4-4d05-956c-67522c710e83

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_ef.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldSetup
import Theorems.hex_48.hex_83.Thm_GroundTheory_Automorphic_AutomorphicForm_unipGL_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function NumberField
open scoped ENNReal NNReal NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.UnfoldGL
open Reduction AutomorphicForm RightCosetSpace RankDecomp CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal.UnfoldGL
theorem _root_.solution (k : ℕ) : Injective (unipOne K n k) := fun _ _ h =>
  unipGL_injective (congrArg Subtype.val h)
end GroundTheory.Automorphic.GJGlobal.UnfoldGL

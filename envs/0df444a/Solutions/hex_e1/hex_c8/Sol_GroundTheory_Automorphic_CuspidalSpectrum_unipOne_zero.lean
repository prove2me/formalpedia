-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.unipOne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:03.766307+00:00
-- url     : https://prove2.me/submissions/ab2e055d-4679-4e99-9800-da563f0e866f

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Theorems.hex_e4.hex_2e.Thm_GroundTheory_Automorphic_AutomorphicForm_unipGL_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (r : ℕ) : unipOne K n r 0 = 1 :=
  Subtype.ext unipGL_zero
end GroundTheory.Automorphic.CuspidalSpectrum

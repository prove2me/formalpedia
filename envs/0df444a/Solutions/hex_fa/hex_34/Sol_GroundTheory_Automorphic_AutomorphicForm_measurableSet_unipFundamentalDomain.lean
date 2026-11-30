-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.measurableSet_unipFundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:23:57.222685+00:00
-- url     : https://prove2.me/submissions/b49d401c-8dcf-4c76-8a2b-359080b61e51

import Mathlib
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Theorems.hex_ac.hex_07.Thm_GroundTheory_Global_measurableSet_fundamentalSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ}
variable (K n r)
variable {K n r}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution : MeasurableSet (unipFundamentalDomain K n r) :=
  MeasurableSet.univ_pi fun _ => GroundTheory.Global.measurableSet_fundamentalSet K
end GroundTheory.Automorphic.AutomorphicForm

-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation.carrier_ofIrreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:27:28.668015+00:00
-- url     : https://prove2.me/submissions/f67e8848-3f99-40a6-979f-5c02ebd310f5

import Mathlib
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Definitions.hex_91.hex_40.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible
import Definitions.hex_71.hex_c2.Def_GroundTheory_AutomorphicForms_GL2Classical_Irreducible
import Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.AutomorphicForm
open NumberField MeasureTheory CuspidalSpectrum Polynomial UnitaryAdmissible
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
namespace GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation
theorem _root_.solution (U : Submodule ℂ (cuspForms K n)) (hU hρ hσ hτ hirr) :
    (ofIrreducible (K := K) (n := n) U hU hρ hσ hτ hirr).carrier = U := rfl
end GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRepresentation

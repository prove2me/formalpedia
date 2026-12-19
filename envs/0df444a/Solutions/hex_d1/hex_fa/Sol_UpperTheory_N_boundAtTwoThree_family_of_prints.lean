-- Prove2me | solution 1 for UpperTheory.N.boundAtTwoThree_family_of_prints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T08:25:36.004631+00:00
-- url     : https://prove2.me/submissions/bb6d336f-7fff-4f4f-bb70-46db64377b77

import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicArithmetic_ResidueCharacters_FamilyBoundAtTwoThreeOfLocalBounds
import Definitions.hex_5c.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowTwo
import Definitions.hex_83.hex_5a.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowThree
import Definitions.hex_d7.hex_54.Def_Development_AutomorphicArithmetic_ResidueCharacters_ThreeHost
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_7d.hex_1c.Def_Development_AutomorphicArithmetic_ResidueCharacters_ClosedOfAll
import Theorems.hex_8e.hex_02.Thm_UpperTheory_N_family_bound_at_two_three_of_local_bounds
import Theorems.hex_c7.hex_1d.Thm_UpperTheory_N_rowThree
import Theorems.hex_f5.hex_ae.Thm_UpperTheory_N_rowTwo
import Theorems.hex_2a.hex_7e.Thm_UpperTheory_N_three_ne_q


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N
namespace UpperTheory.N
theorem _root_.solution (hP : Hypotheses₂) {eps : ℝ} (Fm : FamP eps) : BoundAtTwoAndThreeForFamily Fm :=
  family_bound_at_two_three_of_local_bounds three_ne_q (rowTwo hP) (rowThree hP) Fm
end UpperTheory.N

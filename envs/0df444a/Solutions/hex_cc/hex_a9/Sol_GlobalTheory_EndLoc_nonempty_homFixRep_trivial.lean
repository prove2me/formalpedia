-- Prove2me | solution 1 for GlobalTheory.EndLoc.nonempty_homFixRep_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:06:59.586179+00:00
-- url     : https://prove2.me/submissions/00494250-f7ca-4386-b061-fcf9894136fd

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Theorems.hex_6a.hex_c5.Thm_GlobalTheory_EndLoc_pull_g_one
import Theorems.hex_82.hex_98.Thm_GlobalTheory_EndLoc_lbIso_of_g_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.EndLoc
variable {S : Scheme.{0}}
attribute [instance] HomFixRep.grpA HomFixRep.grpB
namespace GlobalTheory.EndLoc
theorem _root_.solution (A : Over S) [GrpObj A] :
    Nonempty (HomFixRep A (𝟙_ (Over S)) (trivLB _) (trivLB _)) :=
  ⟨HomFixRep.toTrivial A _ _ (lbIso_of_g_one _ _ (pull_g_one _ (fun _ _ => rfl) _)
    (pull_g_one _ (pull_g_one _ (fun _ _ => rfl) _) _))⟩
end GlobalTheory.EndLoc

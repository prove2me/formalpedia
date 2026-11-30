-- Prove2me | solution 1 for GlobalTheory.PolTest.exists_polAV_dim_of_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:15:04.886554+00:00
-- url     : https://prove2.me/submissions/2ac8b426-c53a-467e-a659-539464c0af60

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperHomOfRelAmple
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_92.hex_9b.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_NotRelAmpleOfNotIsProper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.Inh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolTest
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
namespace GlobalTheory.PolTest
theorem _root_.solution (S : Scheme.{0}) [IsEmpty S] (n : ℕ) :
    ∃ P : PolAV S, P.g = n := by
  let P := zeroPolAV S
  refine ⟨@PolAV.mk S P.A P.grp P.isAb n ?_ P.L P.isLB P.rigid P.sym P.ample P.ktriv, rfl⟩
  have : IsEmpty P.A.left := ‹IsEmpty S›
  exact ⟨fun x => isEmptyElim x⟩
end GlobalTheory.PolTest

-- Prove2me | solution 1 for GlobalTheory.PolTest.rigidified_sym_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:15:10.781187+00:00
-- url     : https://prove2.me/submissions/17279d24-2db5-480c-9bbb-7720bafdef95

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_a7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsProperHomOfRelAmple
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_92.hex_9b.Def_Development_AbelianVarietyTheory_Counterexamples_AbelianLawCounterexamples_NotRelAmpleOfNotIsProper
import Theorems.hex_30.hex_55.Thm_GlobalTheory_PolTest_linComb_g_eq_one
import Theorems.hex_35.hex_86.Thm_GlobalTheory_PolTest_exists_gen_of_g_eq_one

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
theorem _root_.solution : Rigidified A (trivLB A.left) ∧ Out.Sym A (trivLB A.left) :=
  ⟨exists_gen_of_g_eq_one _ (linComb_g_eq_one _ (fun _ _ => rfl) _ _),
    fun _ => ⟨⊤, trivial, exists_gen_of_g_eq_one _ (linComb_g_eq_one _ (fun _ _ => rfl) _ _)⟩⟩
end GlobalTheory.PolTest

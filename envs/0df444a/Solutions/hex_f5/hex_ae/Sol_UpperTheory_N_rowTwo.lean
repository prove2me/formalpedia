-- Prove2me | solution 1 for UpperTheory.N.rowTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T08:23:20.172986+00:00
-- url     : https://prove2.me/submissions/44d8bcb6-bcb9-40d1-be89-7ee26e3a4767

import Mathlib
import Definitions.hex_bc.hex_9c.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowThreeC
import Definitions.hex_a8.hex_47.Def_Development_AutomorphicArithmetic_ResidueCharacters_ConclusionSplitOfHub
import Definitions.hex_f2.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwoDecl
import Definitions.hex_0a.hex_b4.Def_Development_AutomorphicArithmetic_ResidueCharacters_LenUnitInvariantsLe
import Definitions.hex_4f.hex_19.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocAll
import Definitions.hex_7f.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumRow
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_5c.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowTwo
import Theorems.hex_30.hex_ea.Thm_UpperTheory_N_rowTwoAt_of_setup
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
namespace UpperTheory.N
theorem _root_.solution : Hypotheses₂ → ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ UpperTheory.N.RowTwoC A B :=
  fun hP => ⟨6000, 30000, by norm_num, by norm_num, fun Fm => ⟨0, fun x _ hx i HW F Cm X C₂ S =>
    UpperTheory.N.rowTwoAt_of_setup hP _ _ (Fm.params x hx i) _ HW F Cm X C₂ S⟩⟩
end UpperTheory.N

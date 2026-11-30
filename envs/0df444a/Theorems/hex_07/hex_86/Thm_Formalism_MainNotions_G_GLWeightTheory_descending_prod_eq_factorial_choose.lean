-- Prove2me | Theorems.hex_07.hex_86.Thm_Formalism_MainNotions_G_GLWeightTheory_descending_prod_eq_factorial_choose
-- name    : Formalism.MainNotions.G.GLWeightTheory.descending_prod_eq_factorial_choose
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:36:10.639204+00:00
-- url     : https://prove2.me/theorems/0786cd71-2e0a-5640-8362-77147fc8b105
-- title:
--   GLWeight Theory: descending prod eq factorial choose
-- statement:
--   The GLWeight Theory construction uses the descending prod eq factorial choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DescendingProdEqFactorialChoose.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DescendingProdEqFactorialChoose.lean#L123-L125

import Definitions.hex_23.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerSumSucc
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {n : ℕ}

theorem Formalism.MainNotions.G.GLWeightTheory.descending_prod_eq_factorial_choose (z : ℤ) (k : ℕ) : ∏ j ∈ Finset.range k, (z - (j : ℤ)) = (k.factorial : ℤ) * Ring.choose z k := by sorry

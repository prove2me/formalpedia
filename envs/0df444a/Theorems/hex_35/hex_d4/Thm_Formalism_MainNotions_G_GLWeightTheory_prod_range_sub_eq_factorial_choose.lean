-- Prove2me | Theorems.hex_35.hex_d4.Thm_Formalism_MainNotions_G_GLWeightTheory_prod_range_sub_eq_factorial_choose
-- name    : Formalism.MainNotions.G.GLWeightTheory.prod_range_sub_eq_factorial_choose
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:34.117419+00:00
-- url     : https://prove2.me/theorems/35d46934-3db8-5b71-96cb-88d6331a7959
-- title:
--   GLWeight Theory: prod range sub eq factorial choose
-- statement:
--   The GLWeight Theory construction uses the prod range sub eq factorial choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralGeneratorsPreserveLattice.lean#L162-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralGeneratorsPreserveLattice.lean#L162-L173

import Definitions.hex_4a.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerMonomial
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_dc.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralGeneratorsPreserveLattice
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
variable {K : Type} [Field K] [CharZero K] {σ : Type}

theorem Formalism.MainNotions.G.GLWeightTheory.prod_range_sub_eq_factorial_choose (w : ℤ) (k : ℕ) :
    (∏ j ∈ Finset.range k, ((w : K) - (j : K))) = (k.factorial : K) * ((Ring.choose w k : ℤ) : K) := by sorry

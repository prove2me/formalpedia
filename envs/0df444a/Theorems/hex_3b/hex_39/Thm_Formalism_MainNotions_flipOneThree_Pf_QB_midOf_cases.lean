-- Prove2me | Theorems.hex_3b.hex_39.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_midOf_cases
-- name    : Formalism.MainNotions.flipOneThree.Pf.QB.midOf_cases
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:13:25.711818+00:00
-- url     : https://prove2.me/theorems/3b39372b-f3e2-5ac6-9da3-771d5d7551e6
-- title:
--   QB: mid Of cases
-- statement:
--   The QB construction uses the mid Of cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubYGenCoefHom.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/SubYGenCoefHom.lean#L36-L52

import Definitions.hex_13.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CoeffSumMonomialLinear
import Definitions.hex_aa.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYGenCoefHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf Formalism.MainNotions.flipOneThree.Pf.QB
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.QB.midOf_cases {r : ℕ} (t : Fin (r + 1 + 1)) :
    (∃ j, t = midI r j) ∨ (midOf t = none ∧ (t = 0 ∨ t = Fin.last (r + 1))) := by sorry

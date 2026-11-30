-- Prove2me | Theorems.hex_07.hex_a0.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_covY
-- name    : Formalism.MainNotions.flipOneThree.Pf.sum_covY
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:04:06.560456+00:00
-- url     : https://prove2.me/theorems/07a0d1aa-ca0a-559b-a0d1-900fee5b3297
-- title:
--   Pf: sum cov Y
-- statement:
--   The Pf construction uses the sum cov Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DeltaPsiH.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DeltaPsiH.lean#L20-L37

import Definitions.hex_91.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SingleWeightOfModelIdentification
import Definitions.hex_82.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DeltaPsiH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.sum_covY (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m) :
    ∑ i : Fin (m + 1), (X (i, (0 : Fin (m + 1))) : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K) * covY K m i = 0 := by sorry

-- Prove2me | Theorems.hex_2c.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_odd_even
-- name    : Formalism.MainNotions.ColumnSystems.Pf.prod_odd_even
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:18:25.229541+00:00
-- url     : https://prove2.me/theorems/2c417e5a-112c-4a95-9182-dd7dcad88786
-- title:
--   Pf: prod odd even
-- statement:
--   The Pf construction uses the prod odd even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L213-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L213-L221

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function

theorem Formalism.MainNotions.ColumnSystems.Pf.prod_odd_even (h : ℕ → ℚ) (n : ℕ) :
    ∏ a ∈ Finset.range (2 * n + 1), h a = h 0 * ∏ i ∈ Finset.range n, (h (2 * i + 1) * h (2 * i + 2)) := by sorry

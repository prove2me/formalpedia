-- Prove2me | Theorems.hex_39.hex_6f.Thm_Formalism_MainNotions_BridgeLemma_sum_inv_sq_le_one_of_two_le
-- name    : Formalism.MainNotions.BridgeLemma.sum_inv_sq_le_one_of_two_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:01:25.414058+00:00
-- url     : https://prove2.me/theorems/396f1b81-8881-53c7-b8f6-b8a6d6f2f769
-- title:
--   Bridge Lemma: sum inv sq le one of two le
-- statement:
--   The Bridge Lemma construction uses the sum inv sq le one of two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PrimeIdealNormRpowSumLe.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PrimeIdealNormRpowSumLe.lean#L11-L23

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain Ideal

theorem Formalism.MainNotions.BridgeLemma.sum_inv_sq_le_one_of_two_le (T : Finset ℕ) (hT : ∀ n ∈ T, 2 ≤ n) : ∑ n ∈ T, ((n : ℝ) ^ 2)⁻¹ ≤ 1 := by sorry

-- Prove2me | Theorems.hex_24.hex_4e.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_padicValNat_factorial_le_real
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.padicValNat_factorial_le_real
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:49:47.616751+00:00
-- url     : https://prove2.me/theorems/244ee82a-2edb-4ec6-ad40-219c0a2895f5
-- title:
--   Zeta Nonvanishing Criteria: padic Val Nat factorial le real
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the padic Val Nat factorial le real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L19-L28

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_bd.hex_af.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_PadicValNatFactorialLeReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
open Polynomial

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.padicValNat_factorial_le_real (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ) :
    (padicValNat ℓ n.factorial : ℝ) ≤ (n : ℝ) / ((ℓ : ℝ) - 1) := by sorry

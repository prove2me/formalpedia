-- Prove2me | Theorems.hex_37.hex_53.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_sum_comp_le_window
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.sum_comp_le_window
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:07:53.644789+00:00
-- url     : https://prove2.me/theorems/37539227-6b91-5953-b841-22762dddb771
-- title:
--   Zeta Nonvanishing Criteria: sum comp le window
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the sum comp le window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L66-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/PadicValNatFactorialLeReal.lean#L66-L81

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

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.sum_comp_le_window (ℓ : ℕ) [Fact ℓ.Prime] (A : Finset ℤ) (f : ℤ → ℤ) (hf : Set.InjOn f A)
    (lo : ℤ) (L D : ℕ) (hA : ∀ j ∈ A, lo ≤ f j ∧ f j < lo + L ∧ f j ≠ 0 ∧ |f j| ≤ D) :
    ((∑ j ∈ A, padicValInt ℓ (f j) : ℕ) : ℝ) ≤ (L : ℝ) / ((ℓ : ℝ) - 1) + Real.logb ℓ D := by sorry

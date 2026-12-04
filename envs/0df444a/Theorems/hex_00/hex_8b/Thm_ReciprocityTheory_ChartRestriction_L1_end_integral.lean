-- Prove2me | Theorems.hex_00.hex_8b.Thm_ReciprocityTheory_ChartRestriction_L1_end_integral
-- name    : ReciprocityTheory.ChartRestriction.L1.end_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:57:16.773585+00:00
-- url     : https://prove2.me/theorems/008b0356-cdc4-4620-b992-c86410a65e8e
-- title:
--   L1: end integral
-- statement:
--   The L1 construction uses the end integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/EndIntegral.lean#L54-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/EndIntegral.lean#L54-L115

import Mathlib
import Definitions.hex_c7.hex_28.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnLat
import Definitions.hex_cb.hex_0b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnEndo
import Definitions.hex_58.hex_b1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgTorInt
import Definitions.hex_c8.hex_21.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormSqrtNegPowPrimeSqSub
import Definitions.hex_97.hex_80.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_EndIntegral
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM

theorem ReciprocityTheory.ChartRestriction.L1.end_integral (d : ℕ) (L : PeriodPair) (hd : d % 4 = 3) (hCM : HasCMBy d L) (l : ℕ)
    [Fact l.Prime] (hl : 5 ≤ l) (hld : ¬ l ∣ d) (hin : ¬ ∃ a : ZMod l, a ^ 2 = -(d : ZMod l))
    (ι : ℂ ≃+* ℂ_[l]) (g2 g3 : ℂ_[l]) (hg : IsGoodModel l L ι g2 g3) :
    IntegralPS ((uSer g2 g3).subst (C (ι (omegaK d)) * lgS g2 g3)) := by sorry

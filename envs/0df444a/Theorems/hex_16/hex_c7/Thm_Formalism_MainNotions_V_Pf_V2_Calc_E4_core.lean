-- Prove2me | Theorems.hex_16.hex_c7.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_core
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.E4.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:19:03.730366+00:00
-- url     : https://prove2.me/theorems/16c71580-5eb3-575b-8be0-5659e8362bf3
-- title:
--   E4: core
-- statement:
--   The E4 construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/VanishingBelowDimensionRule.lean#L338-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/VanishingBelowDimensionRule.lean#L338-L371

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E4

theorem Formalism.MainNotions.V.Pf.V2.Calc.E4.core (hGr : RuleGr) (hIrr : RuleIrr) (hIso : RuleIso) (hShift : RuleShift)
    (hNzd : RuleNzd) (hE1 : EulerAdditivityExactSequence) (hDev : RuleDev) {P : ℤ → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (c : ℕ)
    (hbase : ∀ (k : ℕ) (X : HidaSetting k) (𝔮 : Ideal X.R), IsRel X.𝒜 𝔮 → DimLT X.𝒜 c 𝔮 →
      ∀ m, P (chi [] ((GMod.self X.𝒜).quo 𝔮) m))
    (k : ℕ) (X : HidaSetting k) (ts : List (Deg k × X.R)) : ∀ (F : X.Mod), Valid X.𝒜 ts →
    F.IsGr X.𝒜 → admitted X.𝒜 ts F.Ann → DimLT X.𝒜 (ts.length + c) F.Ann →
    ∀ᶠ m in atTop, P (chi ts F m) := by sorry

-- Prove2me | Theorems.hex_10.hex_cd.Thm_Formalism_MainNotions_V_Pf_V2_Calc_good_step
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.good_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:07:49.825947+00:00
-- url     : https://prove2.me/theorems/10cd4f54-ed77-519e-ad5c-03079cec0763
-- title:
--   Calc: good step
-- statement:
--   The Calc construction uses the good step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleDev.lean#L320-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleDev.lean#L320-L350

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9c.hex_96.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleDev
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
open DirectSum
variable {k : ℕ}

theorem Formalism.MainNotions.V.Pf.V2.Calc.good_step (X : HidaSetting k) (F : X.Mod) {N₀ N' : Submodule X.R F.M} (h : Good X F N₀)
    (hle : N₀ ≤ N') (hN' : F.IsHomSub N') {𝔮' : Ideal X.R} {d' : Deg k} (h1 : 𝔮'.IsPrime)
    (h2 : 𝔮'.IsHomogeneous X.𝒜) (h3 : F.Ann ≤ 𝔮')
    (h4 : Nonempty (SES (F.sub N₀) (F.sub N') (((GMod.self X.𝒜).quo 𝔮').shift d'))) :
    Good X F N' := by sorry

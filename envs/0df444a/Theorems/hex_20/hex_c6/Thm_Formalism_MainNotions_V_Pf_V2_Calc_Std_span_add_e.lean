-- Prove2me | Theorems.hex_20.hex_c6.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Std_span_add_e
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.Std.span_add_e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:07:36.335805+00:00
-- url     : https://prove2.me/theorems/20c61584-1f3f-51c9-8859-e6a6d65928bc
-- title:
--   Std: span add e
-- statement:
--   The Std construction uses the span add e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/RuleFin.lean#L138-L147

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}

theorem Formalism.MainNotions.V.Pf.V2.Calc.Std.span_add_e [IsLocalRing B] (h : Std 𝒜) (m : Deg k) (i : Fin k) (hm : 0 ≤ m) :
    Ideal.span (𝒜 (m + e i) : Set R) ≤
      Ideal.span (𝒜 m : Set R) * Ideal.span (𝒜 (e i) : Set R) := by sorry

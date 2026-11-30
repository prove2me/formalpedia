-- Prove2me | Theorems.hex_13.hex_df.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_admissible_tail_of_cons_mem
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.E4.admissible_tail_of_cons_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:05:19.467735+00:00
-- url     : https://prove2.me/theorems/13dfd420-fc50-5c54-9c39-a2b1b9a7655c
-- title:
--   E4: admissible tail of cons mem
-- statement:
--   The E4 construction uses the admissible tail of cons mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/VanishingBelowDimensionRule.lean#L126-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/VanishingBelowDimensionRule.lean#L126-L131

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
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R)

theorem Formalism.MainNotions.V.Pf.V2.Calc.E4.admissible_tail_of_cons_mem [IsLocalRing B] {d : Deg k} {s : R} {ts : List (Deg k × R)} {J : Ideal R}
    (hA : admitted 𝒜 ((d, s) :: ts) J) : admitted 𝒜 ts (J ⊔ Ideal.span {s}) := by sorry

-- Prove2me | Theorems.hex_10.hex_22.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E2_aaHom_coe
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.E2.aaHom_coe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:19:10.850606+00:00
-- url     : https://prove2.me/theorems/1022e4ec-af61-5811-a7b9-f590d52ee6d2
-- title:
--   E2: aa Hom coe
-- statement:
--   The E2 construction uses the aa Hom coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerIndependenceOfOrder.lean#L203-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerIndependenceOfOrder.lean#L203-L204

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9b.hex_14.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerIndependenceOfOrder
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
open Formalism.MainNotions.V.Pf.V2.Calc.E2
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (s t : R)
open LinearMap (lsmul)

theorem Formalism.MainNotions.V.Pf.V2.Calc.E2.aaHom_coe (x : LinearMap.ker (lsmul R (LinearMap.ker (lsmul R M s)) t)) :
    ((aaHom s t x).1.1 : M) = x.1.1 := by sorry

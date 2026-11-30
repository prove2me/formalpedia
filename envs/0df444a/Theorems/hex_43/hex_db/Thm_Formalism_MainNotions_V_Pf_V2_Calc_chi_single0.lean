-- Prove2me | Theorems.hex_43.hex_db.Thm_Formalism_MainNotions_V_Pf_V2_Calc_chi_single0
-- name    : Formalism.MainNotions.V.Pf.V2.Calc.chi_single0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:19:06.562967+00:00
-- url     : https://prove2.me/theorems/43dbd3fb-beca-5164-88b2-fcba2d8cf67d
-- title:
--   Calc: chi single0
-- statement:
--   The Calc construction uses the chi single0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/UZGen.lean#L158-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/UZGen.lean#L158-L165

import Mathlib
import Definitions.hex_fb.hex_c6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityDegreeZero
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Definitions.hex_bd.hex_2d.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_UZGen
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

theorem Formalism.MainNotions.V.Pf.V2.Calc.chi_single0 {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R] (F : GMod B R k)
    (hF : DirectSum.IsInternal F.gr) (β : B) (m : Deg k) :
    chi [((0 : Deg k), algebraMap B R β)] F m =
      ((Module.length B (F.gr m ⧸ LinearMap.range (LinearMap.lsmul B (F.gr m) β))).toNat : ℤ) -
      ((Module.length B (LinearMap.ker (LinearMap.lsmul B (F.gr m) β))).toNat : ℤ) := by sorry

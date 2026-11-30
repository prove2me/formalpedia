-- Prove2me | solution 1 for GlobalTheory.CMRam.exists_den_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:54:49.469599+00:00
-- url     : https://prove2.me/submissions/b0ed4013-66b5-420a-8964-edc2f106db32

import Mathlib
import Definitions.hex_cc.hex_54.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_TorIsoId
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_f7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationIntegerLeOne
import Definitions.hex_f6.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsInertiaLift
import Theorems.hex_98.hex_e8.Thm_GlobalTheory_UnitDenominatorValuation_exists_unit_denominator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.CMRam GlobalTheory.FieldSize
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CMRam
namespace GlobalTheory.CMRam
theorem _root_.solution {E Ω : Type*} [Field E] [NumberField E] [Field Ω] (ι : E →+* Ω)
    (A : ValuationSubring Ω) {x : E} (hx : A.valuation (ι x) ≤ 1) :
    ∃ s t : 𝓞 E, A.valuation (ι s) = 1 ∧ (s : E) * x = t := by
  first
  | exact @_root_.GlobalTheory.UnitDenominatorValuation.exists_unit_denominator
  | exact _root_.GlobalTheory.UnitDenominatorValuation.exists_unit_denominator
  | (apply _root_.GlobalTheory.UnitDenominatorValuation.exists_unit_denominator <;> assumption)
  | (intros; apply _root_.GlobalTheory.UnitDenominatorValuation.exists_unit_denominator <;> assumption)
  | (intros; apply @_root_.GlobalTheory.UnitDenominatorValuation.exists_unit_denominator <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.UnitDenominatorValuation.exists_unit_denominator ..)
end GlobalTheory.CMRam

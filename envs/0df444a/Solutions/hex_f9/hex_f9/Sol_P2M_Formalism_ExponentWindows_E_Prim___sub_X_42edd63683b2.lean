-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_Prim___sub_X_42edd63683b2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:57:54.993496+00:00
-- url     : https://prove2.me/submissions/b1ebf6e9-8ca5-4607-b367-d90a38444e0b

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_66.hex_b9.Thm_Formalism_WachCohomologyFacts_LaurentOrder_algebraMap_eq
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply



set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries IdempotentNormalFormsRhoFacts GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O}
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution (h4 : B.E4) (a : PowerSeries O) : ∃ c : PowerSeries O, B.γ a - a = X * c := by
  obtain ⟨e, he⟩ := h4
  obtain ⟨a', ha'⟩ : (X : PowerSeries O) ∣ a - C (PowerSeries.constantCoeff a) := by
    rw [PowerSeries.X_dvd_iff]
    simp
  have ha : a = C (PowerSeries.constantCoeff a) + X * a' := by
    rw [← ha']
    ring
  have hC : B.γ (C (PowerSeries.constantCoeff a)) = C (PowerSeries.constantCoeff a) := by
    first
      | exact B.γ.commutes _
      | simpa [PowerSeries.algebraMap_eq] using B.γ.commutes (PowerSeries.constantCoeff a)
  refine ⟨(1 + (e : PowerSeries O) * B.q) * B.γ a' - a', ?_⟩
  have key : B.γ a - a = B.γ (C (PowerSeries.constantCoeff a) + X * a') -
      (C (PowerSeries.constantCoeff a) + X * a') := by
    rw [← ha]
  rw [key, map_add, map_mul, hC, he]
  ring
end Formalism.ExponentWindows.E.Prim

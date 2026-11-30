-- Prove2me | solution 1 for Formalism.ExponentWindows.E.Prim.pshape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:39:24.621061+00:00
-- url     : https://prove2.me/submissions/793795eb-6e94-4352-95af-eb6a51ed1e35

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_3c.hex_d8.Thm_Formalism_ExponentWindows_E_Prim_p_eq
import Theorems.hex_32.hex_bf.Thm_Formalism_ExponentWindows_E_Prim_QQ_p
import Theorems.hex_72.hex_3d.Thm_Formalism_ExponentWindows_E_Prim_prep
import Theorems.hex_b8.hex_50.Thm_Formalism_ExponentWindows_E_iterated_third_estimate_holds
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_30.hex_54.Thm_Formalism_WachCohomologyFacts_PPs_p_eq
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
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution {B : Base O} (hl : ¬ IsUnit (B.ℓ : O)) [IsAdicComplete (Ideal.span {(B.ℓ : O)}) O]
    (h3 : B.E3) (h1 : 1 ≤ B.ℓ) (ell : ℕ) : B.PShape ell := by
  intro s _
  obtain ⟨E, u, hm, hd, hc, hu, hp⟩ := prep hl (QQ_p h3 h1 s)
  refine ⟨E, u, hm, hd, hc, ?_, hu, hp⟩
  obtain ⟨w, hw⟩ := iterated_third_estimate_holds O B h3 s
  have h0 : constantCoeff (B.p s) = (B.ℓ : O) := by
    rw [p_eq, hw]
    simp
  rw [hp, map_mul, ← coeff_zero_eq_constantCoeff_apply (E : PowerSeries O),
    Polynomial.coeff_coe] at h0
  have hu0 : IsUnit (constantCoeff u) := isUnit_iff_constantCoeff.1 hu
  exact ⟨hu0.unit, by rw [IsUnit.unit_spec, mul_comm]; exact h0⟩
end Formalism.ExponentWindows.E.Prim

-- Prove2me | solution 1 for Formalism.ExponentWindows.E.base_ring_good_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:30:13.901787+00:00
-- url     : https://prove2.me/submissions/d3456b0d-223e-48f8-8543-aaa49e9f2f6a

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_a6.hex_86.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e3it
import Theorems.hex_7b.hex_52.Thm_P2M_Formalism_ExponentWindows_E_GoodPlacesAlt_p_dvd__p_e9bb91b7726a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
namespace Formalism.ExponentWindows.E
theorem _root_.solution : BaseGoodOf := by
  intro O _ B j M g h3 h4 hM
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := h4
    rw [he]
    exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩
  · rw [Ideal.mem_span_singleton]
    simp only [Base.ff]
    rw [map_mul, map_pow, map_prod]
    refine mul_dvd_mul (pow_dvd_pow_of_dvd ?_ _) (Finset.prod_dvd_prod_of_dvd _ _ fun s _ => ?_)
    · obtain ⟨e, he⟩ := h4
      rw [he]
      exact ⟨_, rfl⟩
    · rw [map_pow]
      exact pow_dvd_pow_of_dvd (p_dvd_γp B h4 s) _
  · obtain ⟨u, hu⟩ := e3it B h3 j
    rw [Ideal.mem_span_singleton, hu, mul_pow, mul_pow, mul_assoc]
    refine Dvd.dvd.mul_left ?_ _
    simp only [Base.ff]
    refine mul_dvd_mul dvd_rfl ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun s _ => ?_
    rw [← pow_mul]
    exact pow_dvd_pow _ hM
end Formalism.ExponentWindows.E

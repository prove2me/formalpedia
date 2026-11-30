-- Prove2me | solution 1 for Formalism.ExponentWindows.E.lattice_filtration_first_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:17:46.48048+00:00
-- url     : https://prove2.me/submissions/be206b19-8dc7-4052-a8e3-259c0ecf44cf

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_56.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_smul_mem_sm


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
theorem _root_.solution : FrobeniusMapsXPowOf := by
  intro O _ B n _ M V _ _ L Mi h3 h5 hM
  have key : L.FrobeniusMapsXPow M := by
    intro i v hv
    obtain ⟨w, hw, rfl⟩ := mem_sm.1 hv
    obtain ⟨u, hu⟩ := h3
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hM i)
    have h5' := h5 i w hw
    have : B.φ (X ^ M) = (X ^ M * B.q) * ((u : PowerSeries O) ^ M * B.q ^ d * B.q ^ Mi i) := by
      rw [map_pow, hu, mul_pow, mul_pow, ← pow_mul, hd]
      ring
    rw [L.φ_semi, this, mul_smul (X ^ M * B.q), mul_smul ((u : PowerSeries O) ^ M * B.q ^ d)]
    exact smul_mem_sm _ (Submodule.smul_mem _ _ h5')
  refine ⟨key, fun i v hv => ?_⟩
  obtain ⟨w, hw, hw'⟩ := mem_sm.1 (key i v hv)
  rw [← hw', mul_smul]
  exact smul_mem_sm _ (Submodule.smul_mem _ _ hw)
end Formalism.ExponentWindows.E

-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:00:42.163653+00:00
-- url     : https://prove2.me/submissions/af54c63a-ccd1-410d-ab35-6f31eda85897

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_44.hex_02.Thm_GlobalTheory_PhiGam_Model_vv_ne
import Theorems.hex_77.hex_fa.Thm_GlobalTheory_PhiGam_Model_mem_lat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable {k : Type} [Field k]
namespace GlobalTheory.PhiGam.Model
theorem _root_.solution {y : k⸨X⸩} (hy : y ∈ lat k (-1)) :
    ∃ (c : k) (b : k⟦X⟧), y = c • (vv k)⁻¹ + b := by
  obtain ⟨b, rfl⟩ := mem_lat.mp hy
  refine ⟨PowerSeries.constantCoeff b, PowerSeries.mk fun p => PowerSeries.coeff (p + 1) b, ?_⟩
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const b]
  rw [map_add, map_mul, ← vv_eq, HahnSeries.ofPowerSeries_C, smul_eq, algebraMap_eq, zpow_neg_one]
  linear_combination ((PowerSeries.mk fun p => PowerSeries.coeff (p + 1) b : k⟦X⟧) : k⸨X⸩) *
    mul_inv_cancel₀ (vv_ne k)
end GlobalTheory.PhiGam.Model

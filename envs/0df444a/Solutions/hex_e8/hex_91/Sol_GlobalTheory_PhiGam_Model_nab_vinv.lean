-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.nab_vinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:32:10.697329+00:00
-- url     : https://prove2.me/submissions/de4be980-a663-4cd7-84f9-b9face2653a1

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_e0.hex_06.Thm_GlobalTheory_PhiGam_Model_nab_apply
import Theorems.hex_a9.hex_95.Thm_GlobalTheory_PhiGam_Model_g_vinv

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
theorem _root_.solution : nab (lin (gA k)) (vv k)⁻¹ = (vv k)⁻¹ := by
  rw [nab_apply]
  change (vv k)⁻¹ * (gE k (vv k)⁻¹ - (vv k)⁻¹) = _
  rw [g_vinv, add_sub_cancel_left, mul_one]
end GlobalTheory.PhiGam.Model

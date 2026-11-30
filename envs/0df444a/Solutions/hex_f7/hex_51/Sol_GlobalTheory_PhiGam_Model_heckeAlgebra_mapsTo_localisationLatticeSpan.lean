-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.heckeAlgebra_mapsTo_localisationLatticeSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:59:52.085034+00:00
-- url     : https://prove2.me/submissions/368a690d-c122-433e-82c9-4c6885bf195d

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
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
theorem _root_.solution {y : k⸨X⸩} : y ∈ lat k 0 ↔ ∃ b : k⟦X⟧, (b : k⸨X⸩) = y := by rw [mem_lat]; simp only [zpow_zero, mul_one]
end GlobalTheory.PhiGam.Model

-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.condC_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:18:20.520469+00:00
-- url     : https://prove2.me/submissions/167b5e9d-b1bc-45cd-b5ee-ba07140a6fd5

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_5b.hex_5a.Thm_GlobalTheory_PhiGam_Model_condC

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
namespace GlobalTheory.PhiGam.Model
theorem _root_.solution (p : ℕ) [Fact p.Prime] (n : ℕ) (i : ZMod n) :
    CondC ((modModel p n).γ i) (lat (ZMod p) (-1)) := condC (k := ZMod p)
end GlobalTheory.PhiGam.Model

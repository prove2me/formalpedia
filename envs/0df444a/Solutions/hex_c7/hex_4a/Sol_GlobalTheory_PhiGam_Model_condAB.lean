-- Prove2me | solution 1 for GlobalTheory.PhiGam.Model.condAB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:23:28.066048+00:00
-- url     : https://prove2.me/submissions/c8f4037a-ebf0-432a-a669-93d1ef53841d

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
import Theorems.hex_37.hex_e5.Thm_GlobalTheory_PhiGam_Model_sh_lat
import Theorems.hex_93.hex_4e.Thm_GlobalTheory_PhiGam_Model_pull_lat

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
theorem _root_.solution (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ℤ) :
    CondAB (modModel p n).φ (fun _ => (1 - p) * a) (fun _ => (p - 1) * a) (fun _ => lat (ZMod p) a) := by
  intro i
  dsimp only
  have h1 : pull ((modModel p n).φ i) (lat (ZMod p) a) = lat (ZMod p) (p * a) := pull_lat p a
  constructor
  · rw [h1, sh_lat]
    apply le_of_eq
    congr 1
    ring
  · rw [h1, sh_lat]
    apply le_of_eq
    congr 1
    ring
end GlobalTheory.PhiGam.Model

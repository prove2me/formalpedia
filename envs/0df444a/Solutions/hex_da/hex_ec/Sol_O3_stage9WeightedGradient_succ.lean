-- Prove2me | solution 1 for O3.stage9WeightedGradient_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:26:03.361902+00:00
-- url     : https://prove2.me/submissions/514a4a9c-7c75-46f8-9981-f6e7411569a1

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution {d : ℕ}
    (delta : ℕ → ℝ) (g : ℕ → Vec d) (k : ℕ) :
    stage9WeightedGradient delta g (k + 1) =
      stage9WeightedGradient delta g k + delta k • g k := by
  simp [stage9WeightedGradient, Finset.sum_range_succ]
end O3

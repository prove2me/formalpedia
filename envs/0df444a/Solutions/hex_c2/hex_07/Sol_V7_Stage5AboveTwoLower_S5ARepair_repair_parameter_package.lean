-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.repair_parameter_package
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:59.629055+00:00
-- url     : https://prove2.me/submissions/d5546622-777a-4eab-9690-4379fe0b0f7d

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Theorems.hex_57.hex_d1.Thm_V7_Stage5AboveTwoLower_S5ARepair_one_lt_repairTheta
import Theorems.hex_75.hex_83.Thm_V7_Stage5AboveTwoLower_S5ARepair_two_mul_repairTheta_lt_kernelR0

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {p : ℝ} {d : ℕ} (hp : 2 < p) (hd : 2 ≤ d) :
    Stage5AboveTwoLower.kernelR0 p d = min p (3 * Real.log d) ∧
      1 < repairTheta p d ∧
      2 * repairTheta p d < Stage5AboveTwoLower.kernelR0 p d := by
  exact ⟨rfl, one_lt_repairTheta hp hd, two_mul_repairTheta_lt_kernelR0 hp hd⟩
end V7.Stage5AboveTwoLower.S5ARepair

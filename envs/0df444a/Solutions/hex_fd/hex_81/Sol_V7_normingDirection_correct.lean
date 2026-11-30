-- Prove2me | solution 1 for V7.normingDirection_correct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:52:24.56681+00:00
-- url     : https://prove2.me/submissions/e65ed566-beaf-4a89-9f0d-42d80073d32b

import Definitions.hex_85.hex_6b.Def_V7_ControllerStatements
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Theorems.hex_eb.hex_b3.Thm_V7_normingDirection_eq_anchorNormingVector
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_3f.hex_50.Thm_O3_Stage3Anchor_anchorNormingVector_lpNorm
import Theorems.hex_7e.hex_99.Thm_O3_Stage3Anchor_pairing_anchorNormingVector
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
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
open V7
namespace V7
theorem _root_.solution : NormingDirectionStatement := by
  intro p hp d g hg
  have hg0 : g ≠ 0 := by
    intro hzero
    subst g
    have hq0 : 0 < conjugateExponent p :=
      lt_trans zero_lt_one (O3.one_lt_conjugateExponent hp)
    simpa [O3.lpNorm_zero hq0] using hg
  rw [normingDirection_eq_anchorNormingVector]
  exact ⟨O3.Stage3Anchor.anchorNormingVector_lpNorm hp g hg0,
    O3.Stage3Anchor.pairing_anchorNormingVector hp g hg0⟩
end V7

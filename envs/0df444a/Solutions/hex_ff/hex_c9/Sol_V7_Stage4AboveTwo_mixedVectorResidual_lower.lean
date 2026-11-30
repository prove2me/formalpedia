-- Prove2me | solution 1 for V7.Stage4AboveTwo.mixedVectorResidual_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:34.452241+00:00
-- url     : https://prove2.me/submissions/62eb0cd4-4e71-4e40-b27b-933d15a4d8ff

import Definitions.hex_2d.hex_d3.Def_V7_Proofs_Stage4AboveTwo_Identity
import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
import Theorems.hex_a8.hex_74.Thm_V7_Stage4AboveTwo_mixedResidual_lower
import Theorems.hex_35.hex_57.Thm_O3_abs_pairing_le_lpNorm_mul
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg


set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution {p u d : ℝ} (hp : 2 < p)
    (hu : 0 < u) (hd : 0 ≤ d) (a b : Point m) :
    u / 2 * (lpNorm (conjugateExponent p) a) ^ (2 : ℕ) +
        aboveUniformConstant p * (lpNorm p b) ^ p + d * pairing a b ≥
      -(aboveErrorConstant p * (d ^ (2 : ℕ) / u) ^ (aboveErrorPower p)) := by
  have hq := O3.holderConjugate_conjugateExponent (by linarith : 1 < p)
  have habs := O3.abs_pairing_le_lpNorm_mul hq.symm a b
  have hpair : -(lpNorm (conjugateExponent p) a * lpNorm p b) ≤ pairing a b := by
    linarith [neg_le_of_abs_le habs]
  have hdPair := mul_le_mul_of_nonneg_left hpair hd
  have hmix := mixedResidual_lower (p := p) (u := u) (d := d)
    (x := lpNorm (conjugateExponent p) a) (y := lpNorm p b)
    hp hu hd (O3.lpNorm_nonneg _ _) (O3.lpNorm_nonneg _ _)
  linarith
end V7.Stage4AboveTwo

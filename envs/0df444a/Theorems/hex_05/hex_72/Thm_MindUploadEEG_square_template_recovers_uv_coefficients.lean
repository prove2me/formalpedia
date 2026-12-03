-- Prove2me | Theorems.hex_05.hex_72.Thm_MindUploadEEG_square_template_recovers_uv_coefficients
-- name    : MindUploadEEG.square_template_recovers_uv_coefficients
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:44:50.702346+00:00
-- url     : https://prove2.me/theorems/057253e6-0062-5d6e-9fd5-2f8e26eedd3d
-- title:
--   Unit-invariant recovery of two synthetic EEG template coefficients
-- statement:
--   At 80 Hz, define 32-sample square templates $f_i$ and $g_i$ by alternating signs every 4 and every 8 samples, respectively, starting at $+1$. They represent the source's 10 Hz and 5 Hz templates. The exact integer synthetic sample is $x_i=m(af_i+bg_i)$, with integer microvolt coefficients $a,b$ and scale $m=1$ for microvolts or $m=1000$ for nanovolts. Show that
--
--   $$\frac{\sum_i x_i f_i}{32m}=a,\qquad \frac{\sum_i x_i g_i}{32m}=b.$$
--
--   The identities justify units-aware aggregation for this exact synthetic case. They do not assert recovery from real, noisy, or off-template EEG.
-- source:
--   https://github.com/yasufumi-nakata/mind-upload/blob/dda96aa4a9c0dd23a20d178ab84ca298f0020b9d/participation/tasks.py#L175-L195

import Mathlib
open scoped BigOperators

namespace MindUploadEEG
theorem square_template_recovers_uv_coefficients (a b : ℤ) (nano : Bool) :
    let f : Fin 32 → ℤ := fun i => if i.val % 8 < 4 then 1 else -1
    let g : Fin 32 → ℤ := fun i => if i.val % 16 < 8 then 1 else -1
    let m : ℤ := if nano then 1000 else 1
    let sample : Fin 32 → ℤ := fun i => m * (a * f i + b * g i)
    (∑ i, sample i * f i) / (32 * m) = a ∧
      (∑ i, sample i * g i) / (32 * m) = b := by sorry
end MindUploadEEG

-- Prove2me | solution 1 for SharedBregman20261210.two_scale_threshold
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Somehow
-- created : 2026-12-10T20:34:28.388537+00:00
-- url     : https://prove2.me/submissions/86835463-2cee-4df6-860e-64288b2ba80b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ec.hex_fe.Thm_SharedBregman20261210_interior_one_scale
import Theorems.hex_56.hex_fb.Thm_SharedBregman20261210_two_scale_substitution

open SharedBregman20261210

theorem solution : TwoScaleThreshold := by
  exact two_scale_substitution interior_one_scale

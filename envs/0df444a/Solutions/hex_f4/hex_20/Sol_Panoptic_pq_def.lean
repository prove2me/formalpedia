-- Prove2me | solution 1 for Panoptic.pq_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:02:04.352882+00:00
-- url     : https://prove2.me/submissions/e4eb61b4-04af-492d-adc2-a6f8d164e751

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados

set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (s : ℝ) (n fp fn : ℕ) : pq s n fp fn = s / den n fp fn := rfl
end Panoptic

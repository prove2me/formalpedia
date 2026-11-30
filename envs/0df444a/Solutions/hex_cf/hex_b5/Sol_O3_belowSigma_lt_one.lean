-- Prove2me | solution 1 for O3.belowSigma_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:54:59.805542+00:00
-- url     : https://prove2.me/submissions/7fec6573-20da-4248-94ee-53869e1f771b

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {p : ℝ} (hp : BelowTwoRegime p) :
    belowSigma p < 1 := by
  unfold belowSigma
  linarith [hp.2]
end O3

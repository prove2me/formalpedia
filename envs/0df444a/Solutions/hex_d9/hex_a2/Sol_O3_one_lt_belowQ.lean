-- Prove2me | solution 1 for O3.one_lt_belowQ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:55:04.892309+00:00
-- url     : https://prove2.me/submissions/90e033d7-6317-49af-bd64-eaf651ca9844

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {kappa sigma : ℝ}
    (hkappa : 1 < kappa) (hsigma : 0 < sigma) (hsigma1 : sigma < 1) :
    1 < belowQ kappa sigma := by
  have hsigma_sq : sigma ^ 2 < 1 := by nlinarith [sq_nonneg sigma]
  have hsigma_four : sigma ^ 4 < 1 := by
    nlinarith [sq_nonneg (sigma ^ 2)]
  have hkappa_sq : 1 < kappa ^ 2 := by nlinarith [sq_nonneg kappa]
  have hsigma_four_pos : 0 < sigma ^ 4 := pow_pos hsigma 4
  rw [belowQ, lt_div_iff₀ hsigma_four_pos]
  nlinarith
end O3

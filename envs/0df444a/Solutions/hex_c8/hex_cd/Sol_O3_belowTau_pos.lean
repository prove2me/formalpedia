-- Prove2me | solution 1 for O3.belowTau_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:56:02.451613+00:00
-- url     : https://prove2.me/submissions/c458fbde-6e29-4713-86ee-357c3ed40303

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {M lambda sigma : ℝ}
    (hM : 0 < M) (hlambda : 0 < lambda) (hsigma : 0 < sigma) :
    0 < belowTau M lambda sigma := by
  have hls : 0 < lambda * sigma := mul_pos hlambda hsigma
  have hrad : 0 < 1 + 4 * M / (lambda * sigma) := by
    have : 0 < 4 * M / (lambda * sigma) :=
      div_pos (mul_pos (by norm_num) hM) hls
    linarith
  have hsqrt : 0 ≤ Real.sqrt (1 + 4 * M / (lambda * sigma)) :=
    Real.sqrt_nonneg _
  exact div_pos (by norm_num) (by linarith)
end O3

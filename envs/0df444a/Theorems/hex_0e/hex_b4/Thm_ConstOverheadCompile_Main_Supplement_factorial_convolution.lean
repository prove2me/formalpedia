-- Prove2me | Theorems.hex_0e.hex_b4.Thm_ConstOverheadCompile_Main_Supplement_factorial_convolution
-- name    : ConstOverheadCompile.Main.Supplement.factorial_convolution
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-08T03:23:03.386424+00:00
-- url     : https://prove2.me/theorems/0eb48945-9c1b-5ccb-abe8-432d1a7404a4
-- title:
--   Exact factorial convolution for independent samplers
-- statement:
--   For m independent factorial-weight distributions, the convolution coefficient at k is m^k/k!. This is the multinomial identity underlying the four-sampler construction (paper Eq. 96).
-- source:
--   Supporting theorem for Lemma 12 of Quantum circuit compilation with constant overhead, STOC 2027 submission #397, Appendix C.2.

import Mathlib

namespace ConstOverheadCompile.Main.Supplement
theorem factorial_convolution (m k : ℕ) :
    ∑ f ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) k,
      ∏ i : Fin m, (1:ℚ)/(f i).factorial =
      (m:ℚ)^k/(k.factorial:ℚ) := by sorry
end ConstOverheadCompile.Main.Supplement

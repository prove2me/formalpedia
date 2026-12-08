-- Prove2me | Theorems.hex_33.hex_4a.Thm_Turing1936_bessel_zeros_computable
-- name    : Turing1936.bessel_zeros_computable
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:03.085053+00:00
-- url     : https://prove2.me/theorems/334a0bd0-35bb-59e2-9a98-cc03b8f6c87a
-- title:
--   Bessel zeros (§10) — every real zero of a Bessel function of integer order is computable
-- statement:
--   For every integer order $\nu$, every real zero of the Bessel function $J_\nu(x)=\sum_{k\ge0}(-1)^k(x/2)^{2k+\nu}/(k!\,\Gamma(k+\nu+1))$ is a computable number. (For integer order all zeros of $J_\nu$ are real, so this is also the introduction's "real parts of the zeros of the Bessel functions".)
--
--   Differences from the source:
--   - reading: 'the Bessel functions' → J_ν of integer order ν ∈ ℤ, defined by its power series (1/Γ vanishing at the poles, so J_{−n} = (−1)ⁿJₙ); reason: the paper's argument uses (vi) and (x), i.e. power series with computable coefficients; integer order is the classical meaning
--   - encoding: computable number (§2): differs by an integer from the number computed by a circle-free machine → ComputableNumber x: x = z + Σ sₖ2^{-(k+1)} with z ∈ ℤ and s computed by a circle-free standard-form machine on the ℕ-indexed tape; reason: the tape convention changes no computable sequence (each tape is simulated on the other)
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, Real zeros of the Bessel functions are computable (§10), p. 257

import Mathlib
import Definitions.hex_56.hex_bb.Def_Turing1936_Analysis

/-!
# Turing (1936/37): `Turing1936.bessel_zeros_computable`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- Real zeros of the Bessel functions are computable (§10, p. 257): for every integer order `ν`,
every real zero of the Bessel function `J_ν` is a computable number. -/
theorem bessel_zeros_computable (ν : ℤ) (x : ℝ) (hx : besselJ ν x = 0) :
    ComputableNumber x := by sorry

end Turing1936

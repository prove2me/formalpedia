-- Prove2me | Theorems.hex_31.hex_8c.Thm_Turing1936_thm_10_viii
-- name    : Turing1936.thm_10_viii
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:04.878119+00:00
-- url     : https://prove2.me/theorems/318c4f03-663b-5a85-830d-8fa81242ed7a
-- title:
--   §10 theorem (viii) (corrected: modulus N(k); the sequence is a computable sequence of computable numbers) — the limit of a computably convergent sequence is computable
-- statement:
--   If $\gamma_n$ is a computable sequence of computable numbers which converges computably (there is a computable $N(k)$ of an integral variable with $|\gamma_n-\gamma_m|<2^{-k}$ for $n,m>N(k)$), then its limit exists and is a computable number.
--
--   Differences from the source:
--   - correction: computably convergent: a computable integral valued N(ε) of the computable variable ε with |γₙ − γₘ| < ε for n, m > N(ε) (p. 256) → ConvergesComputably: a computable N(k) of an integral variable with |γₙ − γₘ| < 2⁻ᵏ for n, m > N(k); reason: an integral-valued function of a computable variable is given (p. 254–255) by a computable φ on description numbers; by the recursion theorem such an N exists only for eventually constant sequences, so (vii) would fail for Σ 1/k! at x = 1; the literal modulus implies the repaired one
--   - correction: 'the limit of a computably convergent sequence' (any sequence of computable numbers) → the sequence is a computable sequence of computable numbers (γₙ = α_{φ(n)}, φ computable); reason: without it (viii) is false: the n-th dyadic truncation of a non-computable real in [0,1] has the computable modulus N(k) = k + 1 and a non-computable limit; §8 (p. 246) itself says the limit is computable only 'if the sequence of computable numbers is defined by some rule', and the paper applies (viii) only to such sequences (partial sums for π, e)
--   - reading: computable sequence of computable numbers (not defined; 'similar definitions may be given', p. 255) → IsCompSeqOfCompNums a: aₖ = α_{φ(k)} with φ computable (first definition) and every φ(k) satisfactory; reason: the paper's pattern for computable-valued functions, f(αₙ) = α_{φ(n)}
--   - reading: γ(α, n): the number of 1s between the n-th and (n+1)-th 0 of α, for n an integer → gammaFn, n = 0, 1, 2, …, the '0-th 0' being the start of α; reason: the paper does not say where n starts; with this convention every φ : ℕ → ℕ arises
--   - encoding: computable number (§2): differs by an integer from the number computed by a circle-free machine → ComputableNumber x: x = z + Σ sₖ2^{-(k+1)} with z ∈ ℤ and s computed by a circle-free standard-form machine on the ℕ-indexed tape; reason: the tape convention changes no computable sequence (each tape is simulated on the other)
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, §10 theorem (viii), p. 256

import Mathlib
import Definitions.hex_56.hex_bb.Def_Turing1936_Analysis

/-!
# Turing (1936/37): `Turing1936.thm_10_viii`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- §10 theorem (viii) (p. 256): the limit of a computably convergent (corrected modulus)
computable sequence of computable numbers is computable. -/
theorem thm_10_viii (γ : ℕ → ℝ) (hγ : IsCompSeqOfCompNums γ) (hconv : ConvergesComputably γ) :
    ∃ l : ℝ, ComputableNumber l ∧ Filter.Tendsto γ Filter.atTop (nhds l) := by sorry

end Turing1936

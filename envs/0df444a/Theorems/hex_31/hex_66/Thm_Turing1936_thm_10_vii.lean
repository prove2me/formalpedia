-- Prove2me | Theorems.hex_31.hex_66.Thm_Turing1936_thm_10_vii
-- name    : Turing1936.thm_10_vii
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:04.988044+00:00
-- url     : https://prove2.me/theorems/31669f3b-a426-51b4-b973-d1fd9a1e7c81
-- title:
--   §10 theorem (vii) (corrected: modulus N(k) of an integral variable) — power series with computable coefficients converge computably inside the interval of convergence
-- statement:
--   If the coefficients $a_k$ of a power series form a computable sequence of computable numbers and $x$ is a computable number with $|x|$ less than the radius of convergence of $\sum a_kx^k$, then the partial sums $s_n(x)=\sum_{k<n}a_kx^k$ converge computably: there is a computable function $N(k)$ of an integral variable with $|s_n(x)-s_m(x)|<2^{-k}$ whenever $n,m>N(k)$.
--
--   Differences from the source:
--   - correction: computably convergent: a computable integral valued N(ε) of the computable variable ε with |γₙ − γₘ| < ε for n, m > N(ε) (p. 256) → ConvergesComputably: a computable N(k) of an integral variable with |γₙ − γₘ| < 2⁻ᵏ for n, m > N(k); reason: an integral-valued function of a computable variable is given (p. 254–255) by a computable φ on description numbers; by the recursion theorem such an N exists only for eventually constant sequences, so (vii) would fail for Σ 1/k! at x = 1; the literal modulus implies the repaired one
--   - reading: computable sequence of computable numbers (not defined; 'similar definitions may be given', p. 255) → IsCompSeqOfCompNums a: aₖ = α_{φ(k)} with φ computable (first definition) and every φ(k) satisfactory; reason: the paper's pattern for computable-valued functions, f(αₙ) = α_{φ(n)}
--   - reading: 'computably convergent at all computable points in the interior of its interval of convergence' → for computable x with ‖x‖ < radius of FormalMultilinearSeries.ofScalars ℝ a, the partial sums Σ_{k<n} aₖxᵏ converge computably; reason: the interior of the interval of convergence is |x| < R
--   - reading: γ(α, n): the number of 1s between the n-th and (n+1)-th 0 of α, for n an integer → gammaFn, n = 0, 1, 2, …, the '0-th 0' being the start of α; reason: the paper does not say where n starts; with this convention every φ : ℕ → ℕ arises
--   - encoding: computable number (§2): differs by an integer from the number computed by a circle-free machine → ComputableNumber x: x = z + Σ sₖ2^{-(k+1)} with z ∈ ℤ and s computed by a circle-free standard-form machine on the ℕ-indexed tape; reason: the tape convention changes no computable sequence (each tape is simulated on the other)
-- source:
--   Turing, Proc. London Math. Soc. (2) 42, §10 theorem (vii), p. 256

import Mathlib
import Definitions.hex_56.hex_bb.Def_Turing1936_Analysis

/-!
# Turing (1936/37): `Turing1936.thm_10_vii`

A. M. Turing, *On computable numbers, with an application to the Entscheidungsproblem*,
Proc. London Math. Soc. (2) 42 (1937) 230–265; *A Correction*, (2) 43 (1937) 544–546.
-/

namespace Turing1936

/-- §10 theorem (vii) (p. 256): a power series whose coefficients form a computable sequence of
computable numbers is computably convergent (with the corrected modulus) at all computable
points in the interior of its interval of convergence: the partial sums
`sₙ(x) = Σ_{k<n} aₖ xᵏ` converge computably whenever `x` is computable and `|x|` is less than the
radius of convergence. -/
theorem thm_10_vii (a : ℕ → ℝ) (ha : IsCompSeqOfCompNums a) (x : ℝ) (hx : ComputableNumber x)
    (hR : (‖x‖₊ : ENNReal) < (FormalMultilinearSeries.ofScalars ℝ a).radius) :
    ConvergesComputably (fun n => ∑ k ∈ Finset.range n, a k * x ^ k) := by sorry

end Turing1936

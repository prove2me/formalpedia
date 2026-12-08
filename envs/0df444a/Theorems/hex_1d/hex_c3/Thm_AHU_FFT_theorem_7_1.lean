-- Prove2me | Theorems.hex_1d.hex_c3.Thm_AHU_FFT_theorem_7_1
-- name    : AHU.FFT.theorem_7_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:41.280123+00:00
-- url     : https://prove2.me/theorems/1dc33cfe-154a-537e-a46a-fad9c79e6887
-- title:
--   Theorem 7.1 (Convolution Theorem): a ⊛ b = F⁻¹(F(a)·F(b)) for zero-padded length-2n vectors
-- statement:
--   Let $R$ be a commutative ring, $\omega$ a principal $(2n)$th root of unity in $R$ and $2n$ invertible in $R$. Let $a=[a_0,\dots,a_{n-1},0,\dots,0]^T$ and $b=[b_0,\dots,b_{n-1},0,\dots,0]^T$ be column vectors of length $2n$, and $F(a)$, $F(b)$ their length-$2n$ Fourier transforms (with respect to $\omega$). Then the convolution of $[a_0,\dots,a_{n-1}]^T$ and $[b_0,\dots,b_{n-1}]^T$ (a vector of length $2n$) satisfies $a\circledast b=F^{-1}(F(a)\cdot F(b))$, where $\cdot$ is the componentwise product.
--
--   Differences from the source:
--   - reading: the theorem's sentence leaves the ring and root implicit (standing assumptions of §7.1, p. 253; the transform of Theorem 7.1 has length 2n, p. 255: R commutative, ω a principal 2nth root of unity, 2n invertible in R) → binders [CommRing R], IsPrincipalRoot ω (2n), IsUnit ((2n : ℕ) : R); reason: standing assumptions of the section copied into the statement (trap 19); nothing beyond them is assumed
--   - encoding: a ⊛ b for the padded vectors a, b → convolution a b of the unpadded length-n vectors (a Fin (2n) → R vector), transforms applied to pad a, pad b; reason: the book's a ⊛ b is defined for length-n vectors and has length 2n, the length of F^{−1}(F(a)·F(b)); convolving the padded vectors would give length 4n
--   - encoding: column vectors [a0, …, a_{n−1}]^T over R → functions Fin n → R (indices 0, …, n−1); reason: Lean convention; same vectors
--   - encoding: 1/n and ω^{−ik} in F^{−1} (pp. 253–254) → Ring.inverse (n : R) and (Ring.inverse ω)^{ik}; reason: under the hypotheses n is a unit and ω is a unit (ω·ω^{n−1} = 1, footnote p. 253), so Ring.inverse is the genuine inverse; no instance changes
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 7.1, p. 255

import Mathlib
import Definitions.hex_17.hex_bd.Def_AHU_FFT_PrincipalRoot
import Definitions.hex_b6.hex_4d.Def_AHU_FFT_DFT
import Definitions.hex_4f.hex_2c.Def_AHU_FFT_Convolution

namespace AHU.FFT

/-- **Theorem 7.1 (Convolution Theorem)** (Aho–Hopcroft–Ullman 1974, p. 255). Over a commutative
ring `R` with a principal `(2n)`th root of unity `ω`, `2n` invertible: let
`a = [a₀, …, a_{n-1}, 0, …, 0]ᵀ` and `b = [b₀, …, b_{n-1}, 0, …, 0]ᵀ` be column vectors of length
`2n` and `F(a)`, `F(b)` their (length-`2n`) Fourier transforms. Then
`a ⊛ b = F⁻¹(F(a) · F(b))`, the product being componentwise. -/
theorem theorem_7_1 {R : Type*} [CommRing R] (n : ℕ) (ω : R) (hω : IsPrincipalRoot ω (2 * n))
    (hn : IsUnit ((2 * n : ℕ) : R)) (a b : Fin n → R) :
    convolution a b = idft ω (dft ω (pad a) * dft ω (pad b)) := by sorry

end AHU.FFT

-- Prove2me | Theorems.hex_08.hex_b8.Thm_CKKSPrecision_FourierUnits_Aux_char_mod_two_pow
-- name    : CKKSPrecision.FourierUnits.Aux.char_mod_two_pow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:04:28.028124+00:00
-- url     : https://prove2.me/theorems/08b81469-fb2f-51d8-b89b-85db80430f2e
-- title:
--   Even primitive characters modulo $2^{q+3}$ through the generator 5
-- statement:
--   Let $q\ge0$, $m=2^{q+3}$, $r=2^{q+1}$, and let $k$ be odd. There is a Dirichlet character $\chi$ modulo $m$ (with complex values) such that
--
--   1. $\chi$ is primitive (its conductor is $m$);
--   2. $\chi$ is even: $\chi(-1)=1$;
--   3. $\chi(5^j)=e^{-2\pi i jk/r}$ for every $j\ge0$;
--   4. for every function $g:\mathbb Z/m\mathbb Z\to\mathbb C$,
--   $$
--   \sum_{a\in\mathbb Z/m\mathbb Z}\chi(a)\,g(a)=\sum_{j=0}^{r-1}e^{-2\pi i jk/r}\bigl(g(5^j)+g(-5^j)\bigr).
--   $$
--
--   The statement encodes the classical structure $(\mathbb Z/2^{q+3}\mathbb Z)^\times=\{\pm1\}\times\langle 5\rangle$ with $5$ of order $2^{q+1}$: the residues $\pm5^j$, $0\le j<r$, are exactly the units, each represented once. The character is the one trivial on $-1$ that sends the generator $5$ to the primitive $r$-th root of unity $e^{-2\pi i k/r}$; it does not factor through $m/2$ because $5^{r/2}\equiv 1+m/2 \pmod m$ and $\chi(5^{r/2})=-1$.
--
--   **Formalization Note** Mathlib's `DirichletCharacter ℂ m` is a multiplicative character of `ZMod m` vanishing on non-units; `IsPrimitive` means conductor equals level and `Even` means $\chi(-1)=1$.
-- source:
--   Liang, Liu, Fang, Ding, A New Approach to Reducing Modulus Requirements in Homomorphic Computation: Precision Allocation in CKKS, STOC 2027 submission #148, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/148.pdf, structure of (Z/2^n)^x used in Corollary 2.1 proof (p. 5: 5 has order r modulo 4r)

import Mathlib

set_option autoImplicit false

namespace CKKSPrecision.FourierUnits.Aux

theorem char_mod_two_pow (q k : ℕ) (hk : Odd k) :
    ∃ χ : DirichletCharacter ℂ (2 ^ (q + 3)), χ.IsPrimitive ∧ χ.Even ∧
      (∀ j : ℕ, χ ((5 : ZMod (2 ^ (q + 3))) ^ j) =
        Complex.exp (((-2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) ∧
      ∀ g : ZMod (2 ^ (q + 3)) → ℂ, ∑ a, χ a * g a =
        ∑ j ∈ Finset.range (2 ^ (q + 1)),
          Complex.exp (((-2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            (g ((5 : ZMod (2 ^ (q + 3))) ^ j) + g (-((5 : ZMod (2 ^ (q + 3))) ^ j))) := by sorry

end CKKSPrecision.FourierUnits.Aux

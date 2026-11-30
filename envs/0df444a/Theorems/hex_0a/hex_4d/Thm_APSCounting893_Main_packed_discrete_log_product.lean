-- Prove2me | Theorems.hex_0a.hex_4d.Thm_APSCounting893_Main_packed_discrete_log_product
-- name    : APSCounting893.Main.packed_discrete_log_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:31:06.488307+00:00
-- url     : https://prove2.me/theorems/0a4de801-a00d-5afd-aed9-485ebd99d06e
-- title:
--   Prime-residue multiplication by a sum with a zero marker
-- statement:
--   Let $p\ge2$, let $g$ be a natural number, and let $(v_i)_{i\in I}$ be a finite family of natural residues, with $|I|\le2^r$. Put $H=2^{r+\operatorname{bitlength}(p)+1}$. Suppose each packed exponent $e_i$ equals $H$ exactly when $v_i=0$, and each nonzero residue satisfies $e_i<p-1$ and $g^{e_i}\bmod p=v_i$. Then
--   $$
--   \left(\prod_{i\in I}v_i\right)\bmod p=
--   \begin{cases}
--   0,&H\le\sum_{i\in I}e_i,\\
--   g^{\sum_{i\in I}e_i}\bmod p,&\sum_{i\in I}e_i<H.
--   \end{cases}
--   $$
--   The repeated-squaring routine in the statement computes the displayed modular power for every $p\ge2$. The identity includes an empty family and the prime-two boundary. Packing zero detection into the same short summands as the logarithms provides one implicit-sum interface for the CRT multiplication stage.
-- source:
--   Hesse, Allender and Barrington, Uniform Constant-Depth Threshold Circuits for Division and Iterated Multiplication, JCSS 65(4), 2002, author manuscript Section 4, Step 2, p. 9, https://www.cs.rutgers.edu/~allender/papers/division.pdf; the displayed product-from-sum-of-discrete-logarithms identity, with its zero-residue case made explicit by a marker. This arithmetic supports Agarwal, Hari, Pandey and Shukla, submission #893, Theorem 6.4, pp. 25–26.

import Definitions.hex_b4.hex_fa.Def_APSCounting893_Main_SmallPrimeResidueOracles
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.packed_discrete_log_product
    {ι : Type} [Fintype ι] (r p g : ℕ) (v e : ι → ℕ)
    (hp : 2 ≤ p) (hcard : Fintype.card ι ≤ 2^r)
    (he : ∀ i,(v i=0 ↔ e i=2^(r+p.bits.length+1)) ∧
      (v i≠0 → e i < p-1 ∧ g^(e i)%p=v i)) :
    (∏ i,v i)%p =
      if 2^(r+p.bits.length+1) ≤ ∑ i,e i then 0
      else modularPower g (∑ i,e i) p := by sorry

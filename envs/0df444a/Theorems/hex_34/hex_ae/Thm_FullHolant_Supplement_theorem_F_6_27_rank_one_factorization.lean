-- Prove2me | Theorems.hex_34.hex_ae.Thm_FullHolant_Supplement_theorem_F_6_27_rank_one_factorization
-- name    : FullHolant.Supplement.theorem_F_6_27_rank_one_factorization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:52:27.182509+00:00
-- url     : https://prove2.me/theorems/34aed5d0-8f29-55a6-b5ff-d7a196c9e135
-- title:
--   Theorem F.6.27 (proof) — for $r\ge4$, rank-one diagonal slices factor $\tilde f$ into diagonal binaries on the equality matching
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$, and let $E_i=\{L_i,R_i\}$, $i=1,\dots,r$, be pairs of variables that are equality constraints of $F$:
--   $$F(z)\ne0\ \Longrightarrow\ z_{L_i}=z_{R_i}\quad(i=1,\dots,r).$$
--   Suppose $F$ is given on the equality locus by a logical coefficient tensor $h:\mathbb F_2^r\to\mathbb C$, that is, $F(z)=h(z_{L_1},\dots,z_{L_r})$ whenever $z_{L_i}=z_{R_i}$ for all $i$. Assume $r\ge4$ and:
--
--   1. $h$ is nowhere zero and $h(0^r)=1$;
--   2. for all $i\ne j$, the diagonal restriction $h|_{t_i=t_j}$ has tensor rank one, as a function of the common bit and the other $r-2$ bits.
--
--   Then there are $\rho_1,\dots,\rho_r\ne0$ such that
--   $$F(z)=\prod_{i=1}^r B_i(z_{L_i},z_{R_i}),\qquad B_i=\begin{pmatrix}1&0\\0&\rho_i\end{pmatrix},$$
--   for every $z\in\{0,1\}^n$.
--
--   In the proof of Theorem F.6.27, the $E_i$ form the perfect equality matching $W_f$, and the rank-one slices come from the nonzero $(E_i,E_j)$ contractions. Lemma F.6.26 factors $h$ as $\prod_i\rho_i^{t_i}$, and this lemma transfers the factorization to $\tilde f$, which is then a product of $r\ge2$ binary factors. This contradicts the irreducibility of $f$.
--
--   **Formalization Note.** The edges are given by index maps $L,R:\mathrm{Fin}\,r\to\mathrm{Fin}\,n$, and the rank-one hypothesis is stated exactly as in the published `lemma_F_6_26`, which the proof applies. The binary $B_i(u,v)$ is written as `if u = v then (if u then ρ i else 1) else 0`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.27, Step 2 ('Equation (F.30) identifies f̃ with a logical coefficient tensor h(t_1, ..., t_r) on the common bits of the E_k's. ... Removing the nowhere-zero unary phase on the merged variable therefore gives a full-support rank-one diagonal slice of h. ... With h(0^r) = 1, Lemma F.6.26 factors h when r ≥ 4. ... Both cases contradict irreducibility.'), p.F-50 (PDF p.68); Lemma F.6.26, p.F-49 (PDF p.67).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem theorem_F_6_27_rank_one_factorization {n r : ℕ} (hr : 4 ≤ r) (F : (Fin n → Bool) → ℂ) (L R : Fin r → Fin n)
    (h : (Fin r → Bool) → ℂ)
    (hE : ∀ z, F z ≠ 0 → ∀ i, z (L i) = z (R i))
    (hF : ∀ z, (∀ i, z (L i) = z (R i)) → F z = h (fun i => z (L i)))
    (hnz : ∀ t, h t ≠ 0) (h0 : h (fun _ => false) = 1)
    (hrank : ∀ i j : Fin r, i ≠ j → ∃ (v₀ : Bool → ℂ) (v : Fin r → Bool → ℂ),
      ∀ t : Fin r → Bool, t i = t j →
        h t = v₀ (t i) * ∏ k ∈ (Finset.univ.erase i).erase j, v k (t k)) :
    ∃ ρ : Fin r → ℂ, (∀ i, ρ i ≠ 0) ∧
      ∀ z : Fin n → Bool, F z =
        ∏ i, (if z (L i) = z (R i) then (if z (L i) then ρ i else 1) else 0) := by sorry

end FullHolant.Supplement

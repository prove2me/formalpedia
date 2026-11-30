-- Prove2me | Theorems.hex_3b.hex_f9.Thm_FullHolant_Supplement_lemma_F_6_25_lift_reconstruction
-- name    : FullHolant.Supplement.lemma_F_6_25_lift_reconstruction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:27:00.871426+00:00
-- url     : https://prove2.me/theorems/3bf9360d-61d7-5a5f-81b4-b65693de3524
-- title:
--   Lemma F.6.25 (proof) — reversing the unique lift: a factored $(1,3)$ contraction gives a quaternary factor of $\tilde f$
-- statement:
--   Let $F:\{0,1\}^n\to\mathbb C$, and let $a,b,m,k$ be four distinct variables. Suppose every supported string satisfies
--   $$x_a\ne x_m,\qquad x_b\ne x_m ,$$
--   so $m$ is joined to $a$ and $b$ in the zero-pair graph $Z^{\mathrm{cyc}}_f$. Fix a phase $s\ne0$. Suppose the $(a,b)$ phase contraction (Equation (F.26)) factors as a binary on $\{m,k\}$ times a tensor of the remaining coordinates:
--   $$F(x_{a,b\leftarrow0})-s\,F(x_{a,b\leftarrow1})=G(x_m,x_k)\,H(y),$$
--   where $y$ is the restriction of $x$ to $[n]\setminus\{a,b,m,k\}$. Then:
--
--   1. **(quaternary factor)** for every $x$,
--   $$F(x)=Q(x_a,x_b,x_m,x_k)\,H(y),\qquad Q(p,q,r,t)=\begin{cases}G(r,t)/u_s(r),& p=q=1-r,\\0,&\text{otherwise},\end{cases}$$
--   with $u_s(1)=1$ and $u_s(0)=-s$;
--   2. **(size of the complement)** the complementary block $[n]\setminus\{a,b,m,k\}$ has exactly $n-4$ variables.
--
--   In the proof of Lemma F.6.25, $a,b$ are the size-two color class $\{1,3\}$, $m=2$, and $k$ is the mate of $2$ in the contraction's matching (or $k=4$ in the $2+2$ case). The lemma rebuilds $\tilde f$ as a quaternary factor tensored with the remaining binaries. For $n\ge6$ the complementary block is nonempty, so $\tilde f$ is reducible, contradicting irreducibility.
--
--   **Formalization Note.** $F$ stands for the Walsh tensor $\tilde f$ and bits are Booleans, with $1-x_m$ written as negation. The remaining coordinates are indexed by the subtype of variables different from $a,b,m,k$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.25 ('Every contraction is nonzero and equals a nowhere-zero unary u_s times h. Dividing this contraction by the nowhere-zero unary u_s only modifies the matching factor incident with variable 2, so h factors over that matching. In the 2 + 1 case, let k be the mate of variable 2 in this matching. Reversing the unique lift gives a quaternary CP factor on {1, 2, 3, 4} in the 2 + 2 case, or on {1, 2, 3, k} in the 2 + 1 case, tensor the remaining binaries. For n ≥ 6 this contradicts irreducibility.'), p.F-48 (PDF p.66); contraction formula (F.26), p.F-47 (PDF p.65).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_25_lift_reconstruction {n : ℕ} (f : (Fin n → Bool) → ℂ) (a b m k : Fin n) (hab : a ≠ b)
    (ham : a ≠ m) (hbm : b ≠ m) (hak : a ≠ k) (hbk : b ≠ k) (hmk : m ≠ k)
    (hZ : ∀ x, f x ≠ 0 → x a ≠ x m ∧ x b ≠ x m)
    (s : ℂ) (hs : s ≠ 0) (G : Bool → Bool → ℂ)
    (H : ({i : Fin n // i ≠ a ∧ i ≠ b ∧ i ≠ m ∧ i ≠ k} → Bool) → ℂ)
    (hc : ∀ x : Fin n → Bool,
      f (Function.update (Function.update x a false) b false) -
          s * f (Function.update (Function.update x a true) b true) =
        G (x m) (x k) * H (fun i => x i.1)) :
    (∀ x : Fin n → Bool,
      f x = (if x a = !x m ∧ x b = !x m then G (x m) (x k) / (if x m then 1 else -s) else 0) *
        H (fun i => x i.1)) ∧
    Fintype.card {i : Fin n // i ≠ a ∧ i ≠ b ∧ i ≠ m ∧ i ≠ k} = n - 4 := by sorry

end FullHolant.Supplement

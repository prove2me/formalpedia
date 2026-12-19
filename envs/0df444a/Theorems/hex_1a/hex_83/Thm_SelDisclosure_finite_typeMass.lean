-- Prove2me | Theorems.hex_1a.hex_83.Thm_SelDisclosure_finite_typeMass
-- name    : SelDisclosure.finite_typeMass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:32:41.653133+00:00
-- url     : https://prove2.me/theorems/1a83c50f-30b5-5b5a-bcb2-3e35d473e55c
-- title:
--   Type mass in $\mathcal G_N$: $\sum_{|c|=n}w_k(c)=\beta_0(\theta_k)G_N(n)$
-- statement:
--   In the finite-data game $\mathcal G_N$, nature draws the state $\theta_k$ with probability $\beta_0(\theta_k)$, then the number of observations $n$ with probability $G_N(n)$, then $n$ i.i.d. observations from $f_k$. A type is the count vector $c=(c_d)_{d\in\mathcal D}$ with $|c|=\sum_dc_d\le N$. The joint probability of $\theta_k$ and $c$ is
--
--   $$w_k(c)=\beta_0(\theta_k)\,G_N(|c|)\binom{|c|}{c}\prod_df_k(d)^{c_d}.$$
--
--   For every $n\le N$, the types with exactly $n$ observations carry total mass
--
--   $$\sum_{c\in\mathcal T_N:\ |c|=n}w_k(c)=\beta_0(\theta_k)\,G_N(n).$$
--
--   This is the multinomial theorem $\sum_{|c|=n}\binom{n}{c}\prod_df_k(d)^{c_d}=(\sum_df_k(d))^n=1$. It identifies the law of the data fraction $|c|/N$ in each state with $G_N$, which is how the finite-data type distributions are compared with the continuum type distribution in the proof of Theorem 14 (Appendix E).
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 6 p. 23 (PDF 24) (type distribution of G_N) and Appendix E pp. 46-47 (PDF 47-48) (concentration of empirical distributions, bounds b(n,eta))

import Mathlib
import Definitions.hex_92.hex_ac.Def_SelDisclosure_finWeight

namespace SelDisclosure

theorem finite_typeMass {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D) (N : ℕ)
    (GN : ℕ → ℝ) (k : Fin J) (n : ℕ) (hn : n ≤ N) :
    ∑ c ∈ (countTypes D N).filter (fun c => ∑ d, c d = n), finWeight G GN c k =
      G.prior k * GN n := by sorry

end SelDisclosure

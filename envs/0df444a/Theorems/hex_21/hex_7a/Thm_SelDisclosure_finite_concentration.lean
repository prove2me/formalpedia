-- Prove2me | Theorems.hex_21.hex_7a.Thm_SelDisclosure_finite_concentration
-- name    : SelDisclosure.finite_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:32:31.654079+00:00
-- url     : https://prove2.me/theorems/217a14fb-5085-5e77-8697-76c533abdf51
-- title:
--   Concentration in $\mathcal G_N$: atypical types have mass $\le 2|\mathcal D|\beta_0(\theta_k)e^{-\delta^2N/4}$
-- statement:
--   In the finite-data game $\mathcal G_N$ let $w_k(c)$ be the joint probability of the state $\theta_k$ and the type (count vector) $c$ with $|c|=\sum_dc_d$ observations; the observations are i.i.d. draws from $f_k$. Call $c$ *$\delta$-atypical for state $k$* if some coordinate deviates from its conditional mean by at least $\delta N$:
--
--   $$\exists d:\quad \bigl|c_d-|c|\,f_k(d)\bigr|\ \ge\ \delta N .$$
--
--   Then for every $0<\delta\le1$,
--
--   $$\sum_{c\ \delta\text{-atypical for }k}w_k(c)\ \le\ 2\,|\mathcal D|\,\beta_0(\theta_k)\,e^{-\delta^2N/4}.$$
--
--   This is the concentration of the empirical distribution used in the proof of Theorem 14 (Appendix E, the bound $b_=(n,\eta)$ obtained there from the Glivenko–Cantelli theorem). Given the state $\theta_k$, all but an exponentially small mass of finite-data types lie within $\delta N$ of the ray $|c|\,f_k$ through the data-generating distribution.
--
--   **Formalization Note.** The bound is a Chernoff bound for each coordinate, combined with a union bound over the coordinates. It holds uniformly in the number of observations $n\le N$, since the deviation is measured on the scale $N$.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 6 p. 23 (PDF 24) (type distribution of G_N) and Appendix E pp. 46-47 (PDF 47-48) (concentration of empirical distributions, bounds b(n,eta))

import Mathlib
import Definitions.hex_92.hex_ac.Def_SelDisclosure_finWeight

namespace SelDisclosure

open Classical in
theorem finite_concentration {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (N : ℕ) (GN : ℕ → ℝ) (hGN : IsDataCountLaw N GN) (k : Fin J) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∑ c ∈ (countTypes D N).filter
        (fun c => ∃ d, δ * N ≤ |(c d : ℝ) - (∑ d', c d' : ℕ) * G.f k d|), finWeight G GN c k ≤
      2 * Fintype.card D * G.prior k * Real.exp (-(δ ^ 2 * N / 4)) := by sorry

end SelDisclosure

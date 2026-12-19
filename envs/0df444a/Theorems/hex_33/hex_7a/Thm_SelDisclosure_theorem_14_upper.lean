-- Prove2me | Theorems.hex_33.hex_7a.Thm_SelDisclosure_theorem_14_upper
-- name    : SelDisclosure.theorem_14_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:08:25.495511+00:00
-- url     : https://prove2.me/theorems/337a1d2f-1cfa-5765-b5b6-eba5b5579952
-- title:
--   Theorem 14, upper half: $\limsup_N u_{\sigma_N}(\mu f_j)\le u_{\sigma^*}(\mu f_j)$
-- statement:
--   Let $\mathcal G$ be a regular continuum disclosure game satisfying the main-text assumptions (a common data-mass density $g$, continuous on $[0,1]$, with $g(1)=0$). Let $\mathcal G_N$, $N\ge1$, be the finite-data games with the same states $\theta_1\le\dots\le\theta_J$, prior $\beta_0$ and data-generating distributions $f_j$. In $\mathcal G_N$ the number of observations has law $G_N$ on $\{0,\dots,N\}$, with $G_N(n)>0$ for every $n\le N$, and $\mathcal G$ is the limit game of the $\mathcal G_N$ (Definition 6.1: the CDF of $n/N$ converges uniformly to the CDF of $\mu$).
--
--   Let $(\sigma_N,\beta_N)$ be a truth-leaning equilibrium of $\mathcal G_N$ for each $N\ge1$, and let $(\sigma^*,\beta^*)$ be an imitation equilibrium of $\mathcal G$. Write
--
--   $$u_{\sigma_N}(x)=\max\{\mathbb E_{\beta_N(\cdot\mid m)}[\theta] : m\in\mathcal M_N,\ m/N\subseteq x\}$$
--
--   for the extended outcome of $\mathcal G_N$ at a dataset $x$, and $u_{\sigma^*}(\mu f_j)$ for the imitation-equilibrium outcome of the type $\mu f_j$.
--
--   **Claim (upper bound).** For every type $t=\mu f_j$ with $\mu\in(0,1]$ and every $\varepsilon>0$, for all sufficiently large $N$,
--
--   $$u_{\sigma_N}(\mu f_j) < u_{\sigma^*}(\mu f_j)+\varepsilon .$$
--
--   Equivalently, $\limsup_{N\to\infty}u_{\sigma_N}(\mu f_j)\le u_{\sigma^*}(\mu f_j)$.
--
--   This is the second half of the proof of Theorem 14 in Appendix E. Bayes plausibility gives
--
--   $$\sum_j\beta_0(\theta_j)\int_0^1 u_{\sigma_N}(\mu f_j)\,g_j(\mu)\,d\mu\to\mathbb E_{\beta_0}[\theta],$$
--
--   and the continuum outcome satisfies the same identity. Combined with the lower bound, this forces the finite-data outcomes down to $u_{\sigma^*}$.
--
--   **Formalization Note.** Hypotheses and objects are exactly those of `theorem_14_v2`; the conclusion is stated with `Filter.Eventually` along `atTop`.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Theorem 14 (p. 25, PDF 26) and its proof in Appendix E (pp. 46-49, PDF 47-50)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning
import Definitions.hex_64.hex_54.Def_SelDisclosure_IsLimitGame
open MeasureTheory ProbabilityTheory Filter

namespace SelDisclosure

theorem theorem_14_upper {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (hG : MainTextData G) (hreg : Regular G) (GN : ℕ → ℕ → ℝ)
    (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N))
    (hGNpos : ∀ N, 1 ≤ N → ∀ n ≤ N, 0 < GN N n)
    (hlim : IsLimitGame G GN)
    (σN : ℕ → (D → ℕ) → (D → ℕ) → ℝ) (βN : ℕ → (D → ℕ) → Fin J → ℝ)
    (hTL : ∀ N, 1 ≤ N → IsTruthLeaning G N (GN N) (σN N) (βN N))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β)
    (t : ℝ × Fin J) (ht : t.1 ∈ Set.Ioc 0 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, finOutcome G N (βN N) (dataset G t) < outcomeAt G β (dataset G t) + ε := by sorry

end SelDisclosure

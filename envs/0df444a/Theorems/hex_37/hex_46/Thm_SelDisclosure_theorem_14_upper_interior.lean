-- Prove2me | Theorems.hex_37.hex_46.Thm_SelDisclosure_theorem_14_upper_interior
-- name    : SelDisclosure.theorem_14_upper_interior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:10:48.681481+00:00
-- url     : https://prove2.me/theorems/3746b9c0-cd9e-5944-beed-8322cff13c68
-- title:
--   Theorem 14, upper bound at interior types: $\limsup_N u_{\sigma_N}(\mu f_j)\le u_{\sigma^*}(\mu f_j)$ for $0<\mu<1$
-- statement:
--   This is the upper half of Theorem 14 (convergence to the continuum limit) at **interior** types, i.e. types holding a fraction of data strictly between $0$ and $1$.
--
--   Let $\mathcal G$ be a regular main-text continuum game (common data-mass density $g$, continuous on $[0,1]$ with $g(1)=0$). Let $\mathcal G_N$, $N\ge1$, be finite-data games whose observation-count laws $G_N$ give positive probability to every $n\le N$. Assume $\mathcal G$ is the limit game of $(\mathcal G_N)$ (Definition 6.1). Let $(\sigma_N,\beta_N)$ be truth-leaning equilibria of $\mathcal G_N$, and $(\sigma^*,\beta^*)$ an imitation equilibrium of $\mathcal G$.
--
--   Fix a type $t=(\mu,\theta_j)$ with $0<\mu<1$, holding the dataset $\mu f_j$, and fix $\varepsilon>0$. Write $u_{\sigma^*}$ for the continuum outcome and $u_{\sigma_N}$ for the extended outcome of $\mathcal G_N$, i.e. the best posterior mean over messages $m\in\mathcal M_N$ with $m/N\subseteq\mu f_j$. Then for all sufficiently large $N$
--
--   $$u_{\sigma_N}(\mu f_j)\;<\;u_{\sigma^*}(\mu f_j)+\varepsilon .$$
--
--   Combined with the lower bound `SelDisclosure.theorem_14_lower`, this gives pointwise convergence of finite-data outcomes to the imitation-equilibrium outcome at every interior type. It is the main ingredient of the upper bound `SelDisclosure.theorem_14_upper`, whose boundary case $\mu=1$ is treated separately.
--
--   **Formalization Note** The hypotheses are those of `SelDisclosure.theorem_14_upper`, except that the data mass of the type is restricted to the open interval $(0,1)$.
-- source:
--   Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Theorem 14 (p. 25, PDF 26) and Appendix E (pp. 46-50, PDF 47-51); upper half at interior types, cf. the Bayes-plausibility step of Appendix E

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_91.hex_83.Def_SelDisclosure_IsImitationEq_v2
import Definitions.hex_9e.hex_6a.Def_SelDisclosure_IsTruthLeaning
import Definitions.hex_64.hex_54.Def_SelDisclosure_IsLimitGame
open MeasureTheory ProbabilityTheory Filter

namespace SelDisclosure

theorem theorem_14_upper_interior {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D] (G : Game J D)
    (hG : MainTextData G) (hreg : Regular G) (GN : ℕ → ℕ → ℝ)
    (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N))
    (hGNpos : ∀ N, 1 ≤ N → ∀ n ≤ N, 0 < GN N n)
    (hlim : IsLimitGame G GN)
    (σN : ℕ → (D → ℕ) → (D → ℕ) → ℝ) (βN : ℕ → (D → ℕ) → Fin J → ℝ)
    (hTL : ∀ N, 1 ≤ N → IsTruthLeaning G N (GN N) (σN N) (βN N))
    (σ : Kernel (ℝ × Fin J) (D → ℝ)) (β : (D → ℝ) → Fin J → ℝ) (hσ : IsImitationEq_v2 G σ β)
    (t : ℝ × Fin J) (ht : t.1 ∈ Set.Ioo 0 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, finOutcome G N (βN N) (dataset G t) < outcomeAt G β (dataset G t) + ε := by sorry

end SelDisclosure

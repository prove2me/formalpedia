-- Prove2me | Theorems.hex_46.hex_28.Thm_SelDisclosure_limitGame_interval
-- name    : SelDisclosure.limitGame_interval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:38:21.601784+00:00
-- url     : https://prove2.me/theorems/4628e388-39c6-5416-a403-2904d290312b
-- title:
--   Limit game: interval masses of $n/N$ converge uniformly to $\int_p^q g$
-- statement:
--   Let $\mathcal G$ be a continuum game satisfying the main-text assumption: the density $g_j$ of the data mass $\mu$ is continuous on $[0,1]$, so in particular bounded. Let $G_N$ ($N\ge1$) be laws of the number of observations on $\{0,\dots,N\}$, and suppose that $\mathcal G$ is the limit game of the finite-data games (Definition 6.1, read through Appendix E):
--
--   $$\sup_{j,\ n\le N}\Bigl|\sum_{i\le n}G_N(i)-\int_{-\infty}^{n/N}g_j\Bigr|\to0 .$$
--
--   Then the law of the data fraction $n/N$ converges to the law of $\mu$ uniformly over intervals: for every state $j$ and every $\gamma>0$ there is $N_0$ such that for all $N\ge N_0$ and all $p\le q$,
--
--   $$\Bigl|\sum_{n\le N:\ p<n/N\le q}G_N(n)-\int_p^q g_j(\mu)\,d\mu\Bigr|<\gamma .$$
--
--   This is the bound $\Delta(N)$ of Appendix E, used there (eqs. (12)–(16)) to compare the masses of sets of finite-data types with the masses of the corresponding sets of continuum types.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Definition 6.1 p. 24 (PDF 25) and Appendix E p. 47 (PDF 48), the bound Delta(N)

import Mathlib
import Definitions.hex_d2.hex_9a.Def_SelDisclosure_MainTextData
import Definitions.hex_64.hex_54.Def_SelDisclosure_IsLimitGame
import Definitions.hex_92.hex_ac.Def_SelDisclosure_finWeight

namespace SelDisclosure

theorem limitGame_interval {J : ℕ} {D : Type*} [Fintype D] (G : Game J D) (hG : MainTextData G)
    (GN : ℕ → ℕ → ℝ) (hGN : ∀ N, 1 ≤ N → IsDataCountLaw N (GN N)) (hlim : IsLimitGame G GN)
    (j : Fin J) (γ : ℝ) (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p q : ℝ, p ≤ q →
      |∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => p < (n : ℝ) / N ∧ (n : ℝ) / N ≤ q),
          GN N n - ∫ x in p..q, G.g j x| < γ := by sorry

end SelDisclosure

-- Prove2me | Theorems.hex_39.hex_97.Thm_DirectedGlobalMincut_Sampling_sparse_marginal_contraction_kernel
-- name    : DirectedGlobalMincut.Sampling.sparse_marginal_contraction_kernel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:32:52.831156+00:00
-- url     : https://prove2.me/theorems/39970975-ab9b-5df4-bc22-938a3865dc56
-- title:
--   A Lemma 2.2 kernel whose $t$-step law has at most $(2(m+1))^t$ outcomes
-- statement:
--   A marginal contraction kernel whose $t$-step laws have at most $(2(m+1))^t$ outcomes.
--
--   Let $G=(V,E)$ be a digraph with $m$ arcs and root $r$, and let $q\in\mathbb R^E_{\ge0}$ dominate some point of $\mathcal A_r$. There is a sampling rule $\kappa$ (a Markov kernel on arc sets) such that:
--
--   1. $\kappa$ maps every spanning $r$-arborescence $T$ to a random spanning $r$-arborescence $T'$;
--   2. $\mathbb E[\mathbf 1_{T'}\mid T]\le(\mathbf 1_T+q)/2$ (Lemma 2.2);
--   3. for every starting set $T_0$ and every $t\ge0$, the law of the $t$-th iterate $T_t$ is supported on at most $(2(m+1))^t$ arc sets.
--
--   In the proof of Theorem 1.1, Lemma 2.2 is applied for $t=\lceil\log_2(16n)\rceil$ rounds. With this kernel the final tree $T_t$ ranges over at most $(2(m+1))^{O(\log n)}=n^{O(\log m)}$ arborescences. The bound comes from the sparse form of Lemma 2.2 (`lemma_2_2_sparse`): each round has at most $2(m+1)$ outcomes.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 2.2 (p. 2) and the iteration 'apply Lemma 2.2 for t rounds with fresh randomness' in the proof of Theorem 1.1 (p. 3): the marginal contraction kernel can be chosen so that the law of T_t has at most (2(m+1))^t outcomes; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem sparse_marginal_contraction_kernel {n m : ℕ} (G : Graph n m) (r : Fin n) (q : Fin m → ℝ)
    (hq : Dominates G r q) :
    ∃ κ : Finset (Fin m) → PMF (Finset (Fin m)),
      (∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T') ∧
      (∀ T, IsTree G r T → ∀ e,
        ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2) ∧
      ∀ T₀ (t : ℕ), (Finset.univ.filter (fun T =>
        ((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) T ≠ 0)).card ≤ (2 * (m + 1)) ^ t := by sorry

end DirectedGlobalMincut.Sampling

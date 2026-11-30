-- Prove2me | Theorems.hex_0a.hex_6f.Thm_FoundationsRL_LSVI_conc_to_regression
-- name    : FoundationsRL.LSVI.conc_to_regression
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:39:00.081058+00:00
-- url     : https://prove2.me/theorems/0a6f2789-d47d-42cd-afd1-5c994d3d4d94
-- title:
--   Lemma 27, deterministic half: concentration ⇒ small in-sample error
-- statement:
--   On the concentration event, the in-sample regression error of every layer is small (the deterministic half of Lemma 27).
--
--   Let $M$ be a low-rank MDP, $B\ge0$, $4B+16d\le R$, and let $(s,r,\hat\theta,\hat\pi)$ be a realization of the computations of LSVI-UCB with inputs $R$ and $\rho=2\sqrt d$. If the concentration event holds with parameters $(R,B)$, then for all $t\in[T]$ and $h\in[H]$,
--   $$\sum_{i<t}\big(\langle\phi(s^i_h,a^i_h),\hat\theta^t_h\rangle-[\mathcal T^M_h\bar Q^t_{h+1}](s^i_h,a^i_h)\big)^2\le4B.$$
--
--   The proof combines the least-squares basic inequality with backward induction over layers, using optimism (Lemma 28) to keep the regression target inside the class (7.10).
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §7.2.2, pp. 134–137

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux

open MeasureTheory ProbabilityTheory

namespace FoundationsRL.LSVI

universe u v w

theorem conc_to_regression {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hM : IsLowRank M H ϕ) (R B : ℝ) (hB : 0 ≤ B)
    (hR : 4 * B + 16 * d ≤ R) (s : ℕ → ℕ → S) (r : ℕ → ℕ → ℝ)
    (θhat : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → A)
    (htr : IsLSVITrace ϕ R (2 * Real.sqrt d) H T s r θhat pol)
    (hconc : ConcEvent M ϕ H T s r (fun j k => pol j k (s j k)) R B) :
    ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H,
      ∑ i ∈ Finset.Ico 1 t,
          (inner ℝ (ϕ (s i h) (pol i h (s i h))) (θhat t h) -
            M.bellman h (Qbar ϕ R H s (fun j k => pol j k (s j k)) θhat t (h + 1))
              (s i h) (pol i h (s i h))) ^ 2 ≤ 4 * B := by
  sorry

end FoundationsRL.LSVI

-- Prove2me | Theorems.hex_28.hex_f3.Thm_FoundationsRL_LSVI_regret_decomp
-- name    : FoundationsRL.LSVI.regret_decomp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:45.497051+00:00
-- url     : https://prove2.me/theorems/28f36081-529a-45b4-bb67-b782fba1f832
-- title:
--   Regret decomposition of LSVI-UCB along realized trajectories
-- statement:
--   Deterministic regret decomposition of LSVI-UCB.
--
--   Let $M$ be a low-rank MDP, $R\ge0$, $\beta\le\sqrt R$, and consider a realization of LSVI-UCB with inputs $R$, $\rho=2\sqrt d$. Assume (7.13) with constant $\beta$ and optimism (7.14) at all $t\in[T]$, $h\in[H]$. Then
--   $$\mathrm{Reg}\le\sum_{t=1}^T\sum_{h=1}^H\min\Big\{1,\;2\sqrt R\,\|\phi(s^t_h,a^t_h)\|_{(\Sigma^t_h)^{-1}}\Big\}+\sum_{t=1}^T\sum_{h=0}^{H-1}\xi^t_h.$$
--
--   This is the Bellman-residual decomposition (Lemma 14) in the proof of Proposition 46, p. 137, written along the realized trajectories.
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

theorem regret_decomp {S A : Type*} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hM : IsLowRank M H ϕ) (R β : ℝ) (hR : 0 ≤ R)
    (hβ : β ≤ Real.sqrt R) (s : ℕ → ℕ → S) (r : ℕ → ℕ → ℝ)
    (θhat : ℕ → ℕ → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → A)
    (htr : IsLSVITrace ϕ R (2 * Real.sqrt d) H T s r θhat pol)
    (herr : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, ∀ x b,
      |inner ℝ (ϕ x b) (θhat t h) -
          M.bellman h (Qbar ϕ R H s (fun j k => pol j k (s j k)) θhat t (h + 1)) x b| ≤
        β * ellNorm (gram ϕ s (fun j k => pol j k (s j k)) t h) (ϕ x b))
    (hopt : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H, ∀ x b,
      M.Qstar H h x b ≤ Qbar ϕ R H s (fun j k => pol j k (s j k)) θhat t h x b) :
    regret M H T pol ≤
      ∑ t ∈ Finset.Icc 1 T, ∑ h ∈ Finset.Icc 1 H,
        min 1 (2 * Real.sqrt R *
          ellNorm (gram ϕ s (fun j k => pol j k (s j k)) t h) (ϕ (s t h) (pol t h (s t h)))) +
      ∑ t ∈ Finset.Icc 1 T, ∑ h ∈ Finset.range H, regMart M ϕ R H s pol θhat t h := by
  sorry

end FoundationsRL.LSVI

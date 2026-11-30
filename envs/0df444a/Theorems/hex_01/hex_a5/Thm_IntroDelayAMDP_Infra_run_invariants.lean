-- Prove2me | Theorems.hex_01.hex_a5.Thm_IntroDelayAMDP_Infra_run_invariants
-- name    : IntroDelayAMDP.Infra.run_invariants
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:18:37.529439+00:00
-- url     : https://prove2.me/theorems/01a58e60-e16f-577c-aac9-efd4ab97143f
-- title:
--   Deterministic invariants of Algorithm 1
-- statement:
--   On every sample path of Algorithm 1 with $M\ge1$ and $\nu\ge0$:
--
--   1. an estimate $(k,s,a)$ that is unfinished at the start of episode $\kappa$ satisfies $k<\kappa\le k+M$ and has made $\kappa-k-1$ attempts;
--   2. every pair has fewer than $\nu+1$ unfinished estimates at the start of every episode;
--   3. for $k<\kappa<K$, the estimate $(k,s,a)$ is unfinished at the start of episode $\kappa$ if and only if it started and $\kappa\le k+\widehat w_k(s,a)$, where $\widehat w_k(s,a)$ is its final number of attempts; moreover $\widehat w_k(s,a)\le M$, and $\widehat w_k(s,a)=0$ if it did not start;
--   4. the indicator $I_{k,\kappa}(s,a)$ that the attempt of episode $\kappa$ succeeds or randomly stops the estimate is only set for unfinished estimates, and $\sum_\kappa I_{k,\kappa}(s,a)\le1$;
--   5. the piece of the estimate $(k,s,a)$ is $L_{k,h}/2$ if it starts and $0$ otherwise, and it starts if and only if episode $k$ visits $(s,a)$, $q_k(s,a)\ge\theta$ and $(s,a)$ has fewer than $\nu$ unfinished estimates at the start of episode $k$;
--   6. the cumulative received loss satisfies $G_0=0$ and $G_{\kappa+1}(s,a)=G_\kappa(s,a)-B_\kappa(s,a)+\sum_{k<\kappa\text{ unfinished}}L_{k,h}/2\cdot\mathbb 1[\text{started}]$, which is Eq. (32);
--   7. the visit count $N_\kappa(s,a)$ is the number of episodes before $\kappa$ that visit $(s,a)$.
--
--   **Formalization Note** Item 2 has $\nu+1$ instead of the paper's $\nu$, because $\nu$ is real and the start rule only requires fewer than $\nu$ unfinished estimates before the new one starts.
-- source:
--   Kulkarni–Nguyen–Chang–Dai, Introducing Feedback Delays to Non-Delayed Adversarial MDPs, STOC 2027 submission #84 (manuscript sha256 a639c54c…5e3530), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/84.pdf, Algorithm 1 p.16 and Appendix A p.29 (the estimates $(k,s,a)$, $\widehat w_k$, $I_{k,\kappa}$, $u_k$) and proof of Lemma A.5 p.32 ($U_t(s,a)\le\nu$).

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_b6.hex_cb.Def_IntroDelayAMDP_runState
import Definitions.hex_a7.hex_7f.Def_IntroDelayAMDP_alg1Policy
import Definitions.hex_ae.hex_8f.Def_IntroDelayAMDP_alg1Traj
import Definitions.hex_c0.hex_03.Def_IntroDelayAMDP_alg1Ind
import Definitions.hex_79.hex_8c.Def_IntroDelayAMDP_alg1QLow
import Definitions.hex_da.hex_5a.Def_IntroDelayAMDP_alg1BonusQ
import Definitions.hex_75.hex_59.Def_IntroDelayAMDP_alg1Unfinished
import Definitions.hex_0c.hex_bc.Def_IntroDelayAMDP_alg1WHat
import Definitions.hex_2b.hex_5d.Def_IntroDelayAMDP_lossToGo

namespace IntroDelayAMDP.Infra

open Classical in
/-- Deterministic invariants of the run of Algorithm 1 (every sample path). -/
theorem run_invariants {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A]
    {H K : ℕ} (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) (hM : 1 ≤ p.M) (hν : 0 ≤ p.nu) (ω : Tape St A K H) :
    -- an active estimate was started `w + 1` episodes ago and has made `w < M` attempts
    (∀ κ k s a, (runState L P ℓ p ω κ).active k s a →
      k < κ ∧ κ ≤ k + p.M ∧ (runState L P ℓ p ω κ).w k s a + k + 1 = κ) ∧
    -- the number of unfinished estimates of a pair stays below `ν + 1`
    (∀ κ s a, (((Finset.range κ).filter
      (fun k => (runState L P ℓ p ω κ).active k s a)).card : ℝ) < p.nu + 1) ∧
    -- an estimate is active exactly in the episodes `k + 1, …, k + ŵ`
    (∀ κ k s a, k < κ → κ < K → ((runState L P ℓ p ω κ).active k s a ↔
      ((runState L P ℓ p ω K).started k s a ∧ κ ≤ k + alg1WHat L P ℓ p ω k s a))) ∧
    -- an estimate that does not start makes no attempt, and `ŵ ≤ M`
    (∀ k s a, alg1WHat L P ℓ p ω k s a ≤ p.M ∧
      (¬ (runState L P ℓ p ω K).started k s a → alg1WHat L P ℓ p ω k s a = 0)) ∧
    -- the finishing indicators: only attempts can finish, and at most once
    (∀ k κ s a, κ < K → alg1Ind L P ℓ p ω k κ s a → (runState L P ℓ p ω κ).active k s a) ∧
    (∀ k s a, ((Finset.range K).filter (fun κ => alg1Ind L P ℓ p ω k κ s a)).card ≤ 1) ∧
    -- the pieces and the start rule
    (∀ k s a, k < K → (runState L P ℓ p ω K).piece k s a =
      if (runState L P ℓ p ω K).started k s a then
        lossToGo (ℓ k) H (alg1Traj L P ℓ p ω k) (L.layer s) / 2 else 0) ∧
    (∀ k s a, k < K → ((runState L P ℓ p ω K).started k s a ↔
      (alg1Traj L P ℓ p ω k (L.layer s) = (s, a) ∧ p.theta ≤ alg1QLow L P ℓ p ω k s a ∧
        (alg1Unfinished L P ℓ p ω k s a : ℝ) < p.nu))) ∧
    -- the received losses
    (∀ κ s a, κ < K → (runState L P ℓ p ω (κ + 1)).cumG s a =
      (runState L P ℓ p ω κ).cumG s a + (-alg1BonusQ L P ℓ p ω κ s a +
        ∑ k ∈ Finset.range κ,
          if (runState L P ℓ p ω κ).active k s a then (runState L P ℓ p ω K).piece k s a else 0)) ∧
    (∀ s a, (runState L P ℓ p ω 0).cumG s a = 0) ∧
    -- the visit counts
    (∀ κ s a, κ ≤ K → (runState L P ℓ p ω κ).visits s a =
      ((Finset.range κ).filter (fun k => alg1Traj L P ℓ p ω k (L.layer s) = (s, a))).card) := by
  sorry

end IntroDelayAMDP.Infra

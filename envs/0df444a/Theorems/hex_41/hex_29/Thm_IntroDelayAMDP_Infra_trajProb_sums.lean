-- Prove2me | Theorems.hex_41.hex_29.Thm_IntroDelayAMDP_Infra_trajProb_sums
-- name    : IntroDelayAMDP.Infra.trajProb_sums
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:19:08.791867+00:00
-- url     : https://prove2.me/theorems/412900dd-68f3-5019-a59e-e2592e721fa0
-- title:
--   Total mass, visit probabilities and loss-to-go of trajectory probabilities
-- statement:
--   Let $P$ be a transition of a layered AMDP with $H$ layers and $\pi$ a policy, and let $\Pr_\pi(\tau^h=t)$ (`trajProb`) be the probability that the first $h+1$ steps of a trajectory of $\pi$ under $P$ equal $t$. Then:
--
--   1. for every $h<H$, $\sum_t\Pr_\pi(\tau^h=t)=1$;
--   2. for every pair $(s,a)$ with $s\in\mathcal S_h$, $\sum_t\Pr_\pi(\tau^h=t)\,\mathbb 1[(s_h,a_h)=(s,a)]=q^{P,\pi}(s,a)$, the occupancy measure;
--   3. for every per-pair cost $c$ and every pair $(s,a)$ with $s\in\mathcal S_h$, summing over full trajectories ($H=m+1$ steps),
--   $$
--   \sum_t\Pr_\pi(\tau^{m}=t)\,\mathbb 1[(s_h,a_h)=(s,a)]\sum_{h'\ge h}c(s_{h'},a_{h'})=q^{P,\pi}(s,a)\,Q^{\pi}(s,a),
--   $$
--   where $Q^\pi$ is the Q-function of $\pi$ for the cost $c$ (Eq. (12)).
--
--   These identities convert expectations over the trajectory of an episode into occupancy measures and Q-functions.
-- source:
--   Kulkarni–Nguyen–Chang–Dai, Introducing Feedback Delays to Non-Delayed Adversarial MDPs, STOC 2027 submission #84 (manuscript sha256 a639c54c…5e3530), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/84.pdf, Section 2.1 pp.12–13 (occupancy measure, Eq. (12)) and proof of Lemma A.9 p.37 ($\mathbb E[\chi_k L_{k,h}\mid\mathcal F_{k-1}]=(1-u_k)q^{\pi_k}Q^{\pi_k}_k$).

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_88.hex_df.Def_IntroDelayAMDP_IsPolicy
import Definitions.hex_d0.hex_43.Def_IntroDelayAMDP_trajProb
import Definitions.hex_f0.hex_85.Def_IntroDelayAMDP_occ
import Definitions.hex_c8.hex_81.Def_IntroDelayAMDP_qFun

namespace IntroDelayAMDP.Infra

open Classical in
/-- Sums of trajectory probabilities: total mass, visit probabilities, and loss-to-go. -/
theorem trajProb_sums {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}
    (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (π : St → A → ℝ) (hπ : IsPolicy π) :
    (∀ h, h < H → ∑ t : Fin (h + 1) → St × A, trajProb L P π t = 1) ∧
    (∀ h (hh : h < H) (s : St) (a : A), L.layer s = h →
      ∑ t : Fin (h + 1) → St × A, trajProb L P π t * (if t (Fin.last h) = (s, a) then 1 else 0) =
        occ L P π s a) ∧
    (∀ m (hm : m + 1 = H) (c : St → A → ℝ) (s : St) (a : A) (hs : L.layer s ≤ m),
      ∑ t : Fin (m + 1) → St × A, trajProb L P π t *
          (if t ⟨L.layer s, Nat.lt_succ_of_le hs⟩ = (s, a) then
            ∑ i : Fin (m + 1), (if L.layer s ≤ (i : ℕ) then c (t i).1 (t i).2 else 0) else 0) =
        occ L P π s a * qFun L P c π s a) := by sorry

end IntroDelayAMDP.Infra

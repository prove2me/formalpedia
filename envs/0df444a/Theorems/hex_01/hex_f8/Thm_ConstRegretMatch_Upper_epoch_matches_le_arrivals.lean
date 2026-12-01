-- Prove2me | Theorems.hex_01.hex_f8.Thm_ConstRegretMatch_Upper_epoch_matches_le_arrivals
-- name    : ConstRegretMatch.Upper.epoch_matches_le_arrivals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:50:47.284337+00:00
-- url     : https://prove2.me/theorems/01f8c402-145e-59e8-9b69-dcad179b1e32
-- title:
--   p. 41 — at each decision epoch the resolving policy performs at most as many matches as the epoch's arrivals
-- statement:
--   Consider the exhaustive resolving policy with inter-action delay $\tau$ on a matching network with matching matrix $M$ and match values $r>0$: at the decision epoch $t_{k+1}=(k+1)\tau$ it performs the matches $\mathrm{sel}(Q^{t_{k+1}})$, where $\mathrm{sel}$ is any tie-breaking selection of maximizers of the integer program (3) $\max\{r\cdot y: My\le u,\ y\in\mathbb Z^d_{\ge0},\ y_{\mathcal M_0}=0\}$, and then discards the leftover agents of the under-demanded types $\mathcal Q_+$. Here $Q^{t_{k+1}}=q^{+}_{k}+\big(A^{t_{k+1}}-A^{t_k}\big)$ is the pre-match queue, the post-match queue $q^+_k$ of the previous epoch plus the arrivals at times $t_k+1,\dots,t_{k+1}$ (the market starts empty). Then for every arrival path and every $k\ge0$,
--
--   $$\sum_{m}\mathrm{sel}\big(Q^{t_{k+1}}\big)_m\;\le\;\sum_{i}\big(A^{t_{k+1}}_i-A^{t_k}_i\big)=\tau .$$
--
--   The reason is that no non-redundant match can be formed from a post-match queue alone, so every match performed at $t_{k+1}$ contains an agent that arrived during the epoch. The bound controls how much the queues and $h^*$ can change in one epoch.
--
--   **Formalization Note** $\mathrm{sel}(Q^{t_{k+1}})$ is the increment $D^{t_{k+1}}-D^{t_k}$ of the policy's cumulative match counts; the redundant matches are $\mathcal M_0=\{m:z_m\le0\}$ and the discarded types $\mathcal Q_+=\{j:s_j>0\}$ for an arbitrary pair $(z,s)$; no general-position assumption is needed.
-- source:
--   Kerimov, Ashlagi, Gurvich, Dynamic Matching: Characterizing and Achieving Constant Regret, SSRN 3824407 (version of Apr 15, 2023), App. B.1, p. 41: "under the exhaustive resolving policy, any match that is performed at any decision period t_k must contain at least one agent type that arrived between t_{k-1} and t_k. Thus, we have sum_{m in M+} (D^{t_{k+1}}_m - D^{t_k}_m) <= sum_{i in A} (A^{t_{k+1}} - A^{t_k})."

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_4d.hex_a4.Def_ConstRegretMatch_Upper_SPP
import Definitions.hex_3e.hex_72.Def_ConstRegretMatch_Upper_Arrivals
import Definitions.hex_50.hex_d1.Def_ConstRegretMatch_Upper_Policy
import Definitions.hex_6f.hex_e9.Def_ConstRegretMatch_Upper_Resolving

namespace ConstRegretMatch.Upper

/-- App. B.1, p. 41 (first inequality behind Lemma B.2): at every decision epoch the exhaustive
resolving policy performs at most as many matches as there were arrivals during the preceding epoch,
because no match can be formed from the post-match queue alone. -/
theorem epoch_matches_le_arrivals {n d : ℕ} (N : MatchingNetwork n d) (r : Fin d → ℝ)
    (hr : IsMatchValues r) (z : Fin d → ℝ) (s : Fin n → ℝ)
    (sel : (Fin n → ℕ) → Fin d → ℕ) (hsel : IsResolvingSelection N r (Mzero z) sel)
    (τ k : ℕ) (ω : ℕ → Fin n) :
    ∑ m, sel (epochQueue N sel (Qplus s) τ (k + 1) ω) m ≤
      ∑ i, arrivalsBetween ω (k * τ) ((k + 1) * τ) i := by sorry

end ConstRegretMatch.Upper

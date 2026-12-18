-- Prove2me | Theorems.hex_07.hex_14.Thm_BeyondLowerQuota_proposition_22_uqer_no_ejr_subset
-- name    : BeyondLowerQuota.proposition_22_uqer_no_ejr_subset
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:04.495567+00:00
-- url     : https://prove2.me/theorems/071492ea-ac72-53d9-acfc-3771263c5caf
-- title:
--   Proposition 22 — the partial UQER outcome need not contain a size-$k$ EJR+ subset
-- statement:
--   There is an instance and a run of UQER whose final set $W_{j^*}$ has no subset $W\subseteq W_{j^*}$ with $|W|=k$ satisfying EJR+.
--
--   Differences from the source:
--   - encoding: an instance → an instance with voters Fin n and candidates Fin m; reason: every finite instance is a relabelling of one with candidates and voters numbered
-- source:
--   Baychkov, Lackner, Maly, Nardi, Peters, Beyond Lower Quota: Avoiding Overrepresentation in Multi-Winner Voting, arXiv:2606.19968v1, Proposition 22, printed p. 17 (PDF p. 18), proof PDF p. 27

import Mathlib
import Definitions.hex_f9.hex_89.Def_BeyondLowerQuota_EliminationRules

namespace BeyondLowerQuota

/-- **Proposition 22** (arXiv:2606.19968v1, printed p. 17, PDF p. 18; proof PDF p. 27). The partial
outcome `W_{j*}` of UQER (Section 3.4) need not contain a size-`k` subset that satisfies EJR+: there
is an instance and a run of UQER whose final set `W_{j*}` has no subset `W` with `|W| = k`
satisfying EJR+. -/
theorem proposition_22_uqer_no_ejr_subset :
    ∃ (n m : ℕ) (E : Election (Fin n) (Fin m)) (Ws : ℕ → Finset (Fin m)) (jstar : ℕ),
      E.IsUQERRun Ws jstar ∧
        ∀ W : Finset (Fin m), W ⊆ Ws jstar → W.card = E.k → ¬ E.EJRPlus W := by sorry

end BeyondLowerQuota

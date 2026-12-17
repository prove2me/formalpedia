-- Prove2me | Theorems.hex_36.hex_fb.Thm_KeychainProblem_policy_threshold_polytime
-- name    : KeychainProblem.policy_threshold_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:41:26.808491+00:00
-- url     : https://prove2.me/theorems/36fb2828-5bd4-505a-b6c4-40c18e4620d6
-- title:
--   Polynomial-time threshold test for the reward of a policy table
-- statement:
--   For each rational threshold $q$ there is a deterministic polynomial-time test which, on the pair consisting of an explicit scenario instance $I$ and a finite information-set policy table $L$, returns the acceptance word exactly when
--   $$
--   r_I(\operatorname{Protocol2}(L))>q.
--   $$
--   The expectation uses the listed rational scenario weights. The test evaluates candidate policies in the decision version of the hardness reduction.
-- source:
--   Deo-Campo Vuong et al., The Keychain Problem, https://arxiv.org/abs/2509.06187v2, Protocol 2, p. 11, and Appendix E.4, pp. 40–41 (simulation and reward decomposition).

import Definitions.hex_81.hex_92.Def_KeychainProblem_Scenarios
open KeychainProblem

theorem KeychainProblem.policy_threshold_polytime (q : ℚ) :
    ∃ T : List Bool → List Bool, PolyTime T ∧ ∀ (I : ScenInst)
      (L : List (List (Finset (Fin I.n)) × Option (Fin I.n))),
      T (pairEnc I.code.enc (tableCode L).enc) = [true] ↔
        (q : ℝ) < scenReward I (protocol2 (tablePolicy L)) := by sorry

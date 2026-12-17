-- Prove2me | Theorems.hex_19.hex_1b.Thm_Sublemma_MSE_mse_4781908
-- name    : Sublemma.MSE.mse_4781908
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:18.829504+00:00
-- url     : https://prove2.me/theorems/191bf7f1-0955-5b04-b73d-f36c823ad33a
-- title:
--   The doubled-graph reduction for two dominating sets
-- statement:
--   # The doubled-graph reduction for two dominating sets
--
--   Source: https://math.stackexchange.com/questions/4781908
--   Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.
--
--   We verify the reduction using two copies of each vertex. The copies
--   of a vertex are joined. For every original edge, all four pairs of
--   copies are joined. A dominating set of size at most k exists in the
--   original graph exactly when the doubled graph has two dominating sets
--   whose size sum plus intersection size is at most 2k.
-- source:
--   https://math.stackexchange.com/questions/4781908

import Mathlib
import Definitions.hex_10.hex_81.Def_Sublemma_Rem_mse_4781908

set_option autoImplicit false

open Problem

namespace Sublemma.MSE
theorem mse_4781908 : ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    (∃ S : Finset V, dominates G S ∧ S.card ≤ k) ↔
    (∃ A B : Finset (V × Bool),
      dominates (doubled G) A ∧ dominates (doubled G) B ∧
        A.card + B.card + (A ∩ B).card ≤ 2*k) := by sorry
end Sublemma.MSE

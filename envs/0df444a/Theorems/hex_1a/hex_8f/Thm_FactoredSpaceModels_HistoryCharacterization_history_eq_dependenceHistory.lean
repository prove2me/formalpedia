-- Prove2me | Theorems.hex_1a.hex_8f.Thm_FactoredSpaceModels_HistoryCharacterization_history_eq_dependenceHistory
-- name    : FactoredSpaceModels.HistoryCharacterization.history_eq_dependenceHistory
-- status  : Proved
-- author  : @holgerdell
-- created : 2026-12-08T14:51:24.005026+00:00
-- url     : https://prove2.me/theorems/1a8f4f8d-4751-5cc4-934e-d63f5120db1a
-- title:
--   Supplement — History equals the set of possibly dependent coordinates
-- statement:
--   Let $X$ be a random variable defined on a factored space $\Omega=\prod_{i\in I}\Omega_i$ with background variables $U_i$. Write $\bigtriangleup^{\otimes}(\Omega)$ for the distributions that factorize over $\Omega$. For every event $C\subseteq\Omega$, we have
--   $$
--   \mathcal H(X\mid C)
--   =
--   \left\{i\in I \,\middle|\, \exists P\in\bigtriangleup^{\otimes}(\Omega),\quad
--   X\not\mathrel{\perp\!\!\!\perp}^{P} U_i\mid C\right\}.
--   $$
--   The distribution $P$ may depend on $i$.
-- source:
--   factored-space-models commit 1b2fe63fd54d8001a367b313c49f1138f435cdc0, lean/FactoredSpaceModels/HistoryCharacterization.lean, HistoryCharacterization.history_eq_dependenceHistory

import Definitions.hex_ef.hex_d0.Def_FactoredSpaceModels_Probability

open Classical FactoredSpaceModels

variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : FactoredSpace I}
variable [∀ i, Fintype (Ω.Factor i)]

theorem FactoredSpaceModels.HistoryCharacterization.history_eq_dependenceHistory {α : Type*}
    (X : Ω → α) (C : Set Ω) :
    ℋ X C = ({i : I | ∃ P : PMF Ω, Factorizes P ∧
      ¬ CondIndepGivenEvent P X (fun ω => ω i) C} : Finset I) := by sorry

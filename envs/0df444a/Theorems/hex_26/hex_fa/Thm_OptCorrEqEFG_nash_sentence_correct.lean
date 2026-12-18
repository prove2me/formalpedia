-- Prove2me | Theorems.hex_26.hex_fa.Thm_OptCorrEqEFG_nash_sentence_correct
-- name    : OptCorrEqEFG.nash_sentence_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:50:53.365485+00:00
-- url     : https://prove2.me/theorems/26faa67f-9617-5a68-9313-db941ba48a4e
-- title:
--   Truth of the existential sentence for the Nash threshold system
-- statement:
--   Let $G$ be a game on finitely many indexed nodes, with rational objective weights and threshold. Form the existential sentence by introducing one real variable for each distinct probability, payoff, continuation value, and rational coefficient used in equations (34)–(40). Then
--
--   $$
--   \text{the sentence is true in }\mathbb R
--   \quad\Longleftrightarrow\quad
--   \text{the Nash threshold system is feasible}.
--   $$
--
--   Each coefficient is fixed by an integer equation, and every personal-history variable that occurs in the system is represented by its player and sequence of information sets and actions.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, https://arxiv.org/abs/2507.11509v2, Appendix H.1, p. 51, equations (34)–(40).

import Definitions.hex_52.hex_82.Def_OptCorrEqEFG_NashSystem
import Definitions.hex_51.hex_b9.Def_OptCorrEqEFG_NashSentence
open OptCorrEqEFG OptCorrEqEFG.NashFormula

theorem OptCorrEqEFG.nash_sentence_correct {N : ℕ} (G : EFG (Fin N)) (ω : Fin G.n → ℚ) (lam : ℚ) :
    (nashSentence G ω lam).True ↔ G.NashSystem ω lam := by sorry

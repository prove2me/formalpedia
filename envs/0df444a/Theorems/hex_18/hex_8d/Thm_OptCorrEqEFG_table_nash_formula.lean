-- Prove2me | Theorems.hex_18.hex_8d.Thm_OptCorrEqEFG_table_nash_formula
-- name    : OptCorrEqEFG.table_nash_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:41:06.247658+00:00
-- url     : https://prove2.me/theorems/188da267-d6b5-549c-ac88-e8e5fe6f3f48
-- title:
--   Writing the behavioral Nash constraints from a game table
-- statement:
--   On valid working tables for a game $G$, rational weights $\omega$ and threshold $\lambda$, a total polynomial-time map writes the existential-real encoding of the behavioral Nash constraints:
--   $$
--   C(d)=\operatorname{enc}(\varphi_{G,\omega,\lambda}).
--   $$
--   The sentence includes the objective inequality (40) and the optimal-response conditions of Appendix H.1.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, https://arxiv.org/abs/2507.11509v2, Section 2, Appendix A.1, and Appendix H.1, equations (34)–(40). The concrete serialization is the mission’s EFGData and ThrData encoding.

import Definitions.hex_b4.hex_6a.Def_OptCorrEqEFG_GameTables
import Definitions.hex_51.hex_b9.Def_OptCorrEqEFG_NashSentence
open OptCorrEqEFG OptCorrEqEFG.GameTables OptCorrEqEFG.NashFormula Turing.MultiTapeTM

theorem OptCorrEqEFG.table_nash_formula :
    ∃ compile : Data → List Bool, ComputableTidilyInPolyTime compile encData encBits ∧
      ∀ d : Data, (asThreshold d).Valid →
        compile d = (nashSentence (asThreshold d).game.toEFG (asThreshold d).omega (asThreshold d).thr).encode := by sorry

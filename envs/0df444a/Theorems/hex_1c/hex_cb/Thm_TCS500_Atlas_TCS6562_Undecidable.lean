-- Prove2me | Theorems.hex_1c.hex_cb.Thm_TCS500_Atlas_TCS6562_Undecidable
-- name    : TCS500.Atlas.TCS6562.Undecidable
-- status  : Proved
-- author  : @vasek rozhon
-- created : 2026-12-15T09:00:46.107346+00:00
-- url     : https://prove2.me/theorems/1ccb1b74-cabf-5118-83b8-c6fa432283dd
-- title:
--   Undecidability of word equations with linear length constraints (TCS500 #74)
-- statement:
--   An instance consists of a finite nonempty alphabet, finitely many variables, a finite system of word equations over that alphabet and those variables, and a conjunction of integer linear equalities and inequalities on the variable lengths. One substitution of finite words, possibly empty, must satisfy all the equations and length constraints simultaneously. All these data are part of the input.
--
--   No deterministic Turing machine halts on every valid instance and answers YES exactly on the satisfiable instances. Writing $S(I)$ for the existence of such a substitution on a valid input $I$, the claim is
--
--   $$\neg\exists M\; \forall I,\quad M(I)\text{ halts and }(M(I)=\mathrm{YES}\iff S(I)).$$
--
--   This is the negative answer to TCS500 #74. It is the negation of the [original decision statement](https://prove2.me/theorems/39c151d2-7477-5be8-89e8-60e4f04d405c) in the same model.
-- source:
--   TCS500 #74, https://vaclavrozhon.github.io/TCS500/#74. Negation of AtlasA.TCS6562, https://github.com/vaclavrozhon/TCS500/blob/e920544ee63c5033425ab18c5c3f44ab244b6300/Atlas500/GroupA/Logic.lean#L131. Verified disproof of TCS500.Atlas.TCS6562, https://prove2.me/theorems/39c151d2-7477-5be8-89e8-60e4f04d405c. Qiaoshu Li, Undecidability of Word Equations with Length Constraints, https://zenodo.org/records/24817909.

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS6562.Undecidable : ¬ AtlasA.TCS6562 := by sorry

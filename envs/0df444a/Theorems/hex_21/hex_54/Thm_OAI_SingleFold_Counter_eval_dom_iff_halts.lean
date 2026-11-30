-- Prove2me | Theorems.hex_21.hex_54.Thm_OAI_SingleFold_Counter_eval_dom_iff_halts
-- name    : OAI.SingleFold.Counter.eval_dom_iff_halts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T17:49:27.328121+00:00
-- url     : https://prove2.me/theorems/215498dc-3a99-47e0-b7a2-487b8925e54c
-- title:
--   Evaluation of a counter machine terminates iff it halts
-- statement:
--   For a counter machine $M$ and input $d$, let $\mathrm{step}$ return the next configuration, or nothing in the halting state, and let $\mathrm{eval}$ iterate $\mathrm{step}$ from the start configuration as a partial value. Then
--   $$
--   \mathrm{eval}(\mathrm{step},\langle\mathrm{start},d\rangle)\ \text{is defined}\iff M\text{ halts on }d .
--   $$
--
--   This connects the step-function semantics used to simulate Mathlib's machines with the halting predicate used by the arithmetization.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/SingleFold/MacroMachine.lean#L386-L398

import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication
import Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion
import Definitions.hex_93.hex_d5.Def_OAI_NumberTheory_SingleFold_EllipticGrowth
import Definitions.hex_3c.hex_2c.Def_OAI_NumberTheory_SingleFold_Pell
import Definitions.hex_f1.hex_75.Def_OAI_NumberTheory_SingleFold_Power
import Definitions.hex_ae.hex_40.Def_OAI_NumberTheory_SingleFold_Binary
import Definitions.hex_6a.hex_8d.Def_OAI_NumberTheory_SingleFold_Packed
import Definitions.hex_2e.hex_3d.Def_OAI_NumberTheory_SingleFold_CounterMachine
import Definitions.hex_0c.hex_41.Def_OAI_NumberTheory_SingleFold_CounterBounds
import Definitions.hex_d0.hex_01.Def_OAI_NumberTheory_SingleFold_CounterCompilation
import Definitions.hex_40.hex_71.Def_OAI_NumberTheory_SingleFold_MacroMachine

open OAI OAI.SingleFold OAI.SingleFold.Counter
open StateTransition Relation
variable {Q J : Type} [DecidableEq Q] [DecidableEq J]

theorem OAI.SingleFold.Counter.eval_dom_iff_halts (M : Machine Q J) (d : J → ℕ) :
    (eval (step M) ⟨M.start,d⟩).Dom ↔ Halts M d := by sorry

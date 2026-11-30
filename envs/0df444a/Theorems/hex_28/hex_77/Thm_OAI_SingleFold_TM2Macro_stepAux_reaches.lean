-- Prove2me | Theorems.hex_28.hex_77.Thm_OAI_SingleFold_TM2Macro_stepAux_reaches
-- name    : OAI.SingleFold.TM2Macro.stepAux_reaches
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T17:50:49.289299+00:00
-- url     : https://prove2.me/theorems/2877a5fd-fe7e-4799-b643-c3aa36138a38
-- title:
--   The macro program simulates one stack-machine statement
-- statement:
--   Consider Mathlib's stack machine for partial recursive functions, with stacks packed in base $5$ as $\mathrm{pack}(s::l)=5\,\mathrm{pack}(l)+\mathrm{digit}(s)$, and its simulating macro program. For every statement $q$, store value $v$, stack contents $S$ and extra registers $x$, the macro program reaches, in at least one step, from the configuration labelled $(q,v)$ with registers $(\mathrm{pack}\circ S,x)$ the encoding of
--   $$
--   \mathrm{stepAux}(q,v,S),
--   $$
--   the stack-machine configuration after executing $q$.
--
--   Each statement of the stack machine is executed faithfully by a short sequence of macro instructions, and the simulation stays exact on the packed stacks.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/SingleFold/TuringSimulation.lean#L92-L142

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
import Definitions.hex_26.hex_cf.Def_OAI_NumberTheory_SingleFold_TuringSimulation

open OAI OAI.SingleFold OAI.SingleFold.TM2Macro
open Turing Turing.PartrecToTM2 StateTransition Relation
open Macro (mod5)
variable {n : ℕ} {Λ : Type}

theorem OAI.SingleFold.TM2Macro.stepAux_reaches (M : Λ → Stmt Λ) (initial : Λ) (q : Stmt Λ) (v : Store)
    (S : Stack → List Symbol) (x : Fin n → ℕ) :
    Reaches₁ (Macro.step (program M initial)) (codeCfg q v S x) (encode M (TM2.stepAux q v S) x) := by sorry

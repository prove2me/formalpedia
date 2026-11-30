-- Prove2me | Theorems.hex_33.hex_bc.Thm_MIPRE_Halting_primrec_accOf
-- name    : MIPRE.Halting.primrec_accOf
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-15T19:39:29.549172+00:00
-- url     : https://prove2.me/theorems/33bc7a9d-4a7a-4e49-95d8-7c7765f0205a
-- title:
--   The budgeted acceptance test of a tabulated decider is primitive recursive
-- statement:
--   The data of the ambient cost model are binary trees (`Data`), in which numbers, bit strings, tuples and programs are encoded; `Machine.runForD pd x k` runs the datum `pd`, read as a program, on the datum `x` for a cost budget `k`, and returns `some r` if the run halts within the budget with result `r` and `none` otherwise (a total, computable function). For a datum `pd`, a level $n$ and bit strings $x, y, a, b$, the Boolean `accOf pd n x y a b` is `true` exactly when running `pd` on the encoding of $(n, x, y, a, b)$ under the budget
--
--   $$ \mathtt{acceptBudget}\ (n^n)\ n\ x\ y\ a\ b \;=\; n^n \cdot \bigl(|\mathrm{encode}(x, y, a, b)| + 1\bigr)^n $$
--
--   halts within the budget with output `encode true`. Let $\alpha$ be a `Primcodable` type and let $pd : \alpha \to \mathtt{Data}$ and $lvl : \alpha \to \mathbb{N}$ be primitive recursive. Then the function on quintuples $q = (q_1, x, y, a, b) \in \alpha \times \mathrm{BitStr}^4$ given by $q \mapsto \mathtt{accOf}\ (pd\ q_1)\ (lvl\ q_1)\ x\ y\ a\ b$ is primitive recursive.
--
--   This is the first half of obligation **O2** of blueprint `rem:compression-abstract`, the computability of the acceptance table of the tabulated game: acceptance by a decider is a $\Sigma_1$ statement, and `accOf` decides it from the encoded decider program alone, at the budget $n^n$ that $n$-boundedness supplies (`MIPRE.Halting.accOf_iff` relates it to `Decider.Accepts` under that bound). The statement is generic in the ambient parameter type $\alpha$ so that `primrec_tabOf` can use it at any tuple shape without recomposing it.
--
--   **Formalization Note** `accOf pd n x y a b := decide (Machine.runForD pd (encode (n, x, y, a, b)) (Decider.acceptBudget (n ^ n) n x y a b) = some (encode true))`, with `Decider.acceptBudget T k x y a b := T * ((encode (x, y, a, b) : Data).size + 1) ^ k` and `Data.size` the number of nodes of a datum; `runForD` iterates the step function `3 k` times and reads off the result if the configuration reached is final. The decider is a datum `pd : Data`, not a `Prog`, so that `Primrec` can mention it; The argument is `q : α × BitStr × BitStr × BitStr × BitStr`, with `q.1 : α` and `q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2` the four strings. Hypotheses: `[Primcodable α]`, `hpd : Primrec pd`, `hlvl : Primrec lvl`. The source compiles it under `set_option maxHeartbeats 1000000`. Namespace `MIPRE.Halting`, module `MIPRE.Foundations.Halting.Tabulate`.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Halting/Tabulate.lean#L689-L730

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_07.hex_8f.Def_MIPRE_Foundations_Cost_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_3c.hex_5c.Def_MIPRE_Foundations_Cost_Encoding
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_e1.hex_3c.Def_MIPRE_HaltingGameValue
import Definitions.hex_a8.hex_f0.Def_MIPRE_Foundations_GameDescription
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_de.hex_62.Def_MIPRE_Foundations_Cost_Toolkit
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_4c.hex_18.Def_MIPRE_Foundations_Cost_Machine
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_c8.hex_6e.Def_MIPRE_Foundations_Cost_Loops
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_b8.hex_3f.Def_MIPRE_Foundations_Cost_Codable
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_92.hex_62.Def_MIPRE_Foundations_Cost_MachineData
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_e3.hex_d4.Def_MIPRE_Foundations_Cost_Interpreter
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_34.hex_54.Def_MIPRE_Foundations_Cost_MachineBound
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_b6.hex_7e.Def_MIPRE_Foundations_Cost_Universal
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_a9.hex_d0.Def_MIPRE_Foundations_Cost_Kleene
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_12.hex_52.Def_MIPRE_Foundations_Cost_FromPartrec
import Definitions.hex_4a.hex_af.Def_MIPRE_Foundations_Cost_FromPartrec_B
import Definitions.hex_e9.hex_c9.Def_MIPRE_Foundations_Cost_Partrec
import Definitions.hex_46.hex_3e.Def_MIPRE_Foundations_Cost_Partrec_B
import Definitions.hex_f6.hex_12.Def_MIPRE_Foundations_Cost_Semidecide
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_74.hex_ed.Def_MIPRE_Foundations_Halting_Freeze
import Definitions.hex_ac.hex_3b.Def_MIPRE_Foundations_Halting_Classes
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_87.hex_02.Def_MIPRE_Foundations_Cost_Numeric
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_7c.hex_54.Def_MIPRE_Foundations_Halting_Lists
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_72.hex_40.Def_MIPRE_Foundations_Halting_Wrapper
import Definitions.hex_99.hex_d6.Def_MIPRE_Foundations_Halting_Enumerate
import Definitions.hex_84.hex_6c.Def_MIPRE_Foundations_Cost_BoundedEval
import Definitions.hex_d2.hex_ed.Def_MIPRE_Foundations_Halting_Tabulate

open MIPRE
open MIPRE.Halting
open MIPRE.Cost
open HaltingGameValue (GameData)
set_option maxHeartbeats 1000000

theorem MIPRE.Halting.primrec_accOf {α : Type*} [Primcodable α] {pd : α → Data} {lvl : α → ℕ}
    (hpd : Primrec pd) (hlvl : Primrec lvl) :
    Primrec fun q : α × BitStr × BitStr × BitStr × BitStr =>
      accOf (pd q.1) (lvl q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by sorry

-- Prove2me | Theorems.hex_03.hex_0f.Thm_MIPRE_Repeat_loop_calls_time
-- name    : MIPRE.Repeat.loop_calls_time
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-16T15:44:55.238073+00:00
-- url     : https://prove2.me/theorems/030f5394-037f-465a-a74c-fa6274cb8f32
-- title:
--   The calls of the coordinate loop to the input decider, through the universal machine, within a uniform bound: M bounds the size of the data each is called on
-- statement:
--   A statement of the module `MIPRE.Foundations.Repeat.DeciderCost` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The running time of the repeated decider. `repDecider_timeBound`: when the input sampler and decider run within `R.S (|d| + 1)^{R.k}` and `R.D (|d| + 1)^{R.k}` at index `n`, the repeated decider on `(λ, τ, β)` runs within `c (W + 1)^m (|d| + 1)^{e (R.k + 1)}` for constants `c, m, e` independent of everything and `W` any number dominating the parameters (`DecDom`). The cost is the explicit one of `prepProg_runs` and `coordLoop_runs_bounded`, dominated piece by piece as in `SamplerCost.lean`; the one point of care is that the sanitized inputs of the loop are no larger than the raw ones…
--
--   The calls of the coordinate loop to the input decider, through the universal machine,
--   within a uniform bound: `M` bounds the size of the data each is called on.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.Repeat
--   open MIPRE.Cost MIPRE.Cost.Data MIPRE.Cost.Prog MIPRE.CL
--
--   theorem MIPRE.Repeat.loop_calls_time (D : Decider) (n : ℕ) (R : Budget) (hD : D.TimeBoundAt n R.D R.k)
--       (s k : ℕ) (remX remY remA remB : List Data) :
--       ∃ fq : Data → Data, ∀ q ∈ decQueries (encode D.prog) (encode n) s k remX remY remA remB,
--         ∃ t ≤ selfUniversal.bound.eval (esize D.prog +
--           (esize n + ((list remX).size + (list remY).size + (list remA).size + (list remB).size + 3)
--             + 1) +
--           R.D * ((list remX).size + (list remY).size + (list remA).size + (list remB).size + 3 + 1)
--             ^ R.k),
--           Eval [q] selfUniversal.univ (fq q) t
--   ```
--
--   **Formalization Note** `MIPRE.Repeat.loop_calls_time` is declared in `MIPRE/Foundations/Repeat/DeciderCost.lean`, lines 275–310. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Repeat/DeciderCost.lean#L275-L310

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_b8.hex_1a.Def_MIPRE_Foundations_GameDouble
import Definitions.hex_20.hex_08.Def_MIPRE_Foundations_GapCompression
import Definitions.hex_2d.hex_c8.Def_MIPRE_Foundations_VerifierValue
import Definitions.hex_33.hex_a5.Def_MIPRE_Foundations_Pipeline_Budget
import Definitions.hex_05.hex_f3.Def_MIPRE_Foundations_Pipeline_Repetition
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_ed.hex_3c.Def_MIPRE_Foundations_Halting_Descriptions
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_7c.hex_54.Def_MIPRE_Foundations_Halting_Lists
import Definitions.hex_8f.hex_7f.Def_MIPRE_Foundations_Halting_Lists_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_a1.hex_f9.Def_MIPRE_Foundations_Halting_Arith
import Definitions.hex_4f.hex_d9.Def_MIPRE_Foundations_Repeat_Prims
import Definitions.hex_27.hex_87.Def_MIPRE_Foundations_Repeat_MapLoop
import Definitions.hex_e2.hex_30.Def_MIPRE_Foundations_Cost_Toolkit_B
import Definitions.hex_06.hex_2c.Def_MIPRE_Foundations_Repeat_Sampler
import Definitions.hex_e0.hex_49.Def_MIPRE_Foundations_CL_Repeat
import Definitions.hex_7f.hex_2c.Def_MIPRE_Foundations_Repeat_Bits
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_62.hex_97.Def_MIPRE_Foundations_Repeat_RepSampler
import Definitions.hex_fb.hex_6d.Def_MIPRE_Foundations_Repeat_Dom
import Definitions.hex_8e.hex_42.Def_MIPRE_Foundations_Repeat_SamplerCost
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_50.hex_f1.Def_MIPRE_Foundations_Repeat_DecLoop
import Definitions.hex_80.hex_33.Def_MIPRE_Foundations_Halting_Serial
import Definitions.hex_4b.hex_49.Def_MIPRE_Foundations_Repeat_DecMain
import Definitions.hex_a4.hex_30.Def_MIPRE_Foundations_Repeat_RepDecider
import Definitions.hex_bb.hex_b8.Def_MIPRE_Foundations_Repeat_DeciderCost

open MIPRE
open MIPRE.Repeat
open MIPRE.Cost MIPRE.Cost.Data MIPRE.Cost.Prog MIPRE.CL

theorem MIPRE.Repeat.loop_calls_time (D : Decider) (n : ℕ) (R : Budget) (hD : D.TimeBoundAt n R.D R.k)
    (s k : ℕ) (remX remY remA remB : List Data) :
    ∃ fq : Data → Data, ∀ q ∈ decQueries (encode D.prog) (encode n) s k remX remY remA remB,
      ∃ t ≤ selfUniversal.bound.eval (esize D.prog +
        (esize n + ((list remX).size + (list remY).size + (list remA).size + (list remB).size + 3)
          + 1) +
        R.D * ((list remX).size + (list remY).size + (list remA).size + (list remB).size + 3 + 1)
          ^ R.k),
        Eval [q] selfUniversal.univ (fq q) t := by sorry

-- Prove2me | Theorems.hex_1b.hex_0e.Thm_MIPRE_Cost_Prog_coordLoop_runs_bounded
-- name    : MIPRE.Cost.Prog.coordLoop_runs_bounded
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-16T15:24:45.095805+00:00
-- url     : https://prove2.me/theorems/1b0e73c9-d1e1-4a17-9427-f94427a55fff
-- title:
--   The loop halts within (k + 1) · coordIter Z Tu when univ answers every potential query within Tu and the sizes in play are bounded by Z
-- statement:
--   A statement of the module `MIPRE.Foundations.Repeat.DecLoop` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The coordinate loop of the repeated decider. The repeated decider of `thm:parallel-repetition` runs the input decider `D̄` on each of the `k` coordinates of its input (`planning/repetition-verifier.md`, R3(c)). This module is that loop, on the state `(k, remX, remY, remA, remB, ctx)` — `k` a unary counter, `remX, remY` the questions still to be cut into blocks of `s`, `remA, remB` the answers still to be checked, `ctx = (D̄, n, s, B)`: * `preProg` cuts a block off `remX` and `remY`, checks that the current answers are bit strings of length at most `B` (`okBits`), and returns the query `(D̄,…
--
--   **The loop halts within `(k + 1) · coordIter Z Tu`** when `univ` answers every potential
--   query within `Tu` and the sizes in play are bounded by `Z`.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.Cost
--   open MIPRE.Cost.Prog
--   open MIPRE.Cost.Data
--
--   theorem MIPRE.Cost.Prog.coordLoop_runs_bounded {univ : Prog} (hU : univ.WellScoped 1) (dD nD : Data) (s B : ℕ)
--       (fq : Data → Data) (Tu Z : ℕ) :
--       ∀ (k : ℕ) (remX remY remA remB : List Data) (env : Env),
--         (∀ q ∈ decQueries dD nD s k remX remY remA remB, ∃ t ≤ Tu, Eval [q] univ (fq q) t) →
--         s + B + (list remX).size + (list remY).size + (list remA).size + (list remB).size +
--           (decCtx dD nD s B).size + (ofNat k).size + 10 ≤ Z →
--         ∃ r t, t ≤ (k + 1) * coordIter Z Tu ∧
--           Eval (decState (ofNat k) remX remY remA remB (decCtx dD nD s B) :: env)
--             (.loop (coordBody univ)) r t
--   ```
--
--   **Formalization Note** `MIPRE.Cost.Prog.coordLoop_runs_bounded` is declared in `MIPRE/Foundations/Repeat/DecLoop.lean`, lines 792–891. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/Repeat/DecLoop.lean#L792-L891

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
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
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_19.hex_05.Def_MIPRE_Foundations_Cost_Interpreter_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_65.hex_89.Def_MIPRE_Foundations_Cost_Universal_B
import Definitions.hex_03.hex_d1.Def_MIPRE_Foundations_Cost_Kleene_B
import Definitions.hex_50.hex_f1.Def_MIPRE_Foundations_Repeat_DecLoop

open MIPRE
open MIPRE.Cost
open MIPRE.Cost.Prog
open MIPRE.Cost.Data

theorem MIPRE.Cost.Prog.coordLoop_runs_bounded {univ : Prog} (hU : univ.WellScoped 1) (dD nD : Data) (s B : ℕ)
    (fq : Data → Data) (Tu Z : ℕ) :
    ∀ (k : ℕ) (remX remY remA remB : List Data) (env : Env),
      (∀ q ∈ decQueries dD nD s k remX remY remA remB, ∃ t ≤ Tu, Eval [q] univ (fq q) t) →
      s + B + (list remX).size + (list remY).size + (list remA).size + (list remB).size +
        (decCtx dD nD s B).size + (ofNat k).size + 10 ≤ Z →
      ∃ r t, t ≤ (k + 1) * coordIter Z Tu ∧
        Eval (decState (ofNat k) remX remY remA remB (decCtx dD nD s B) :: env)
          (.loop (coordBody univ)) r t := by sorry

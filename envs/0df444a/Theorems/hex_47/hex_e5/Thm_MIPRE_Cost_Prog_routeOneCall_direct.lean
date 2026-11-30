-- Prove2me | Theorems.hex_47.hex_e5.Thm_MIPRE_Cost_Prog_routeOneCall_direct
-- name    : MIPRE.Cost.Prog.routeOneCall_direct
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T02:10:30.496104+00:00
-- url     : https://prove2.me/theorems/47e56ed1-3824-4225-9c5c-307b98f9e11b
-- title:
--   Lemma routeOneCall_direct of the MIP* = RE formalization
-- statement:
--   A statement of the module `MIPRE.Foundations.CL.DetypingProgCall` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). A total query router with at most one sampler call. The preprocessing program either supplies a direct result, or an argument and continuation context. Only the latter branch calls the supplied sampler. The postprocessor is total on raw data, so malformed inputs preserve termination whenever routing preserves the sampler index.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.Cost
--   open MIPRE.Cost.Prog
--   open MIPRE.Cost.PolyTimeFun
--
--   theorem MIPRE.Cost.Prog.routeOneCall_direct (route : PolyTimeFun Data (Bool × Data))
--       (p : Prog) (post : PolyTimeFun (Data × Data) Data) (x r : Data)
--       (h : route x = (false, r)) : ∃ t, (routeOneCall route p post).Runs x r t
--   ```
--
--   **Formalization Note** `MIPRE.Cost.Prog.routeOneCall_direct` is declared in `MIPRE/Foundations/CL/DetypingProgCall.lean`, lines 54–61. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/CL/DetypingProgCall.lean#L54-L61

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_83.hex_82.Def_MIPRE_Foundations_CL_DetypingProgFinite
import Definitions.hex_7d.hex_85.Def_MIPRE_Foundations_CL_DetypingProgCall

open MIPRE
open MIPRE.Cost
open MIPRE.Cost.Prog
open MIPRE.Cost.PolyTimeFun

theorem MIPRE.Cost.Prog.routeOneCall_direct (route : PolyTimeFun Data (Bool × Data))
    (p : Prog) (post : PolyTimeFun (Data × Data) Data) (x r : Data)
    (h : route x = (false, r)) : ∃ t, (routeOneCall route p post).Runs x r t := by sorry

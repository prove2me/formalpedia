-- Prove2me | Theorems.hex_46.hex_39.Thm_MIPRE_SAT_Circuit_evalBits_gateBits
-- name    : MIPRE.SAT.Circuit.evalBits_gateBits
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T02:12:56.340789+00:00
-- url     : https://prove2.me/theorems/4639d4a8-e1e0-4302-b9b3-38eba024acb6
-- title:
--   Correctness of all five gate operations over every characteristic-two ring containing a root of the supplied modulus
-- statement:
--   A statement of the module `MIPRE.Foundations.SAT.GateFieldEval` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). Uniform field evaluation of a routed gate. Field elements are coefficient vectors modulo a supplied binary monic polynomial. Gate indices stay binary, including on malformed inputs.
--
--   Correctness of all five gate operations over every characteristic-two ring
--   containing a root of the supplied modulus.
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.SAT
--   open MIPRE.SAT.Circuit
--   open MIPRE.Cost MIPRE.LowDegree MIPRE.LowDegree.BinaryPolynomial
--   variable {R : Type*} [CommRing R]
--
--   theorem MIPRE.SAT.Circuit.evalBits_gateBits [CharP R 2] (z : R) (p : BitStr) (hp : p ≠ [])
--       (hroot : z ^ p.length = BinaryPolynomial.evalBits z p) (x : ℕ → BitStr) (w : List BitStr) (g : Gate)
--       (hw : ∀ j ∈ g.refs, (w.getD j []).length = p.length) :
--       BinaryPolynomial.evalBits z (gateBits p x w g) =
--         gateValue (fun i => BinaryPolynomial.evalBits z (x i)) (fun j => BinaryPolynomial.evalBits z (w.getD j [])) g
--   ```
--
--   **Formalization Note** `MIPRE.SAT.Circuit.evalBits_gateBits` is declared in `MIPRE/Foundations/SAT/GateFieldEval.lean`, lines 75–101. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository. The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Foundations/SAT/GateFieldEval.lean#L75-L101; blueprint lem:pcp-circuit-evaluator

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial
import Definitions.hex_b7.hex_4a.Def_MIPRE_Foundations_LowDegree_BinaryConstants
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_21.hex_e1.Def_MIPRE_Foundations_SAT_Tseitin
import Definitions.hex_05.hex_cd.Def_MIPRE_Foundations_SAT_GateProg
import Definitions.hex_28.hex_11.Def_MIPRE_Foundations_SAT_InputRouting
import Definitions.hex_c1.hex_a7.Def_MIPRE_Foundations_SAT_InputRoutingProg
import Definitions.hex_22.hex_44.Def_MIPRE_Foundations_SAT_CircuitArithmetization
import Definitions.hex_0b.hex_e9.Def_MIPRE_Foundations_SAT_GateFieldEval

open MIPRE
open MIPRE.SAT
open MIPRE.SAT.Circuit
open MIPRE.Cost MIPRE.LowDegree MIPRE.LowDegree.BinaryPolynomial
variable {R : Type*} [CommRing R]

theorem MIPRE.SAT.Circuit.evalBits_gateBits [CharP R 2] (z : R) (p : BitStr) (hp : p ≠ [])
    (hroot : z ^ p.length = BinaryPolynomial.evalBits z p) (x : ℕ → BitStr) (w : List BitStr) (g : Gate)
    (hw : ∀ j ∈ g.refs, (w.getD j []).length = p.length) :
    BinaryPolynomial.evalBits z (gateBits p x w g) =
      gateValue (fun i => BinaryPolynomial.evalBits z (x i)) (fun j => BinaryPolynomial.evalBits z (w.getD j [])) g := by sorry

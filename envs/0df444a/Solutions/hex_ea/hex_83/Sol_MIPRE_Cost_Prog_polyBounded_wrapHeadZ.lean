-- Prove2me | solution 1 for MIPRE.Cost.Prog.polyBounded_wrapHeadZ
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-15T20:51:58.574184+00:00
-- url     : https://prove2.me/submissions/5964fa30-7565-4d25-bc4a-2dd79aa8b27b

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/Halting/WrapperCost.lean (solution of MIPRE.Cost.Prog.polyBounded_wrapHeadZ);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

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
import Definitions.hex_2a.hex_a3.Def_MIPRE_Foundations_Halting_PolyBounded
import Definitions.hex_33.hex_7c.Def_MIPRE_Foundations_Halting_WrapperCost

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.Cost
open Polynomial
/-- The size of the binary encoding of `n` is polynomially bounded. -/
theorem polyBounded_esize_nat : PolyBounded fun n => esize n :=
  ((PolyBounded.size.const_mul 4).add_const 1).mono fun n => esize_nat_le n
end MIPRE.Cost

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.Cost.Prog
open Cost
open Data
variable {ℓ : ℕ} (U : UniversalMachine) (S : CL.Sampler ℓ)
theorem _root_.solution {Cf : ℕ → ℕ} (hCf : PolyBounded Cf) (kf : ℕ)
    (hdim : PolyBounded S.dim) : PolyBounded fun n => wrapHeadZ U S Cf kf n := by
  set q : Data := encode CL.Sampler.Query.dimension with hq
  have h1 : PolyBounded fun _ : ℕ => esize S.prog := PolyBounded.const _
  have h2 : PolyBounded fun n : ℕ => esize n := polyBounded_esize_nat
  have h3 : PolyBounded fun _ : ℕ => q.size := PolyBounded.const _
  have h4 : PolyBounded fun n : ℕ => esize (S.dim n) := polyBounded_esize_nat.comp hdim
  have h5 : PolyBounded fun n : ℕ => Cf n * (q.size + 1) ^ kf :=
    hCf.mul (PolyBounded.const _)
  have h6 : PolyBounded fun n : ℕ =>
      U.bound.eval (esize S.prog + (esize n + q.size + 1) + Cf n * (q.size + 1) ^ kf) :=
    PolyBounded.eval _ (((h1.add (h2.add_const (q.size + 1))).add h5))
  have h7 : PolyBounded fun n : ℕ => (Nat.size (S.dim n) + 2) *
      ((S.dim n + 1) * (4 * S.dim n + 14) + 7 * esize (S.dim n) + 8 * S.dim n + 90) :=
    ((PolyBounded.size.comp hdim).add_const 2).mul
      ((((hdim.add_const 1).mul ((hdim.const_mul 4).add_const 14)).add
        (h4.const_mul 7)).add ((hdim.const_mul 8).add_const 90))
  exact ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add_const 10
end MIPRE.Cost.Prog

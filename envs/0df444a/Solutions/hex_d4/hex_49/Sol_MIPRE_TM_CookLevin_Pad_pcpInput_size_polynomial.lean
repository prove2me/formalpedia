-- Prove2me | solution 1 for MIPRE.TM.CookLevin.Pad.pcpInput_size_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T04:08:16.416987+00:00
-- url     : https://prove2.me/submissions/cb41eeea-8911-4346-acb3-d07ebc3eb722

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/TM/CookLevin/PcpViewSize.lean (solution of MIPRE.TM.CookLevin.Pad.pcpInput_size_polynomial);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Computability.Language
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_c8.hex_b3.Def_MIPRE_Foundations_CL_Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_30.hex_8e.Def_MIPRE_Foundations_SAT_Circuit
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_c9.hex_2f.Def_MIPRE_Foundations_CL_Closure
import Definitions.hex_1e.hex_5a.Def_MIPRE_Foundations_CL_Closure_B
import Definitions.hex_58.hex_e3.Def_MIPRE_Foundations_CL_Sampler
import Definitions.hex_1f.hex_25.Def_MIPRE_Foundations_Verifier
import Definitions.hex_d7.hex_f7.Def_MIPRE_Foundations_SAT_Succinct
import Definitions.hex_f2.hex_0c.Def_MIPRE_Foundations_SAT_Decoupled
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_6e.hex_f4.Def_MIPRE_Foundations_SAT_Pcp
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_19.hex_30.Def_MIPRE_Foundations_SAT_ArrayProg
import Definitions.hex_6f.hex_d0.Def_MIPRE_Foundations_Cost_Iterates
import Definitions.hex_be.hex_8b.Def_MIPRE_Foundations_LowDegree_UnaryDegreeArithmetic
import Definitions.hex_80.hex_ef.Def_MIPRE_Foundations_Cost_BinaryArithmetic
import Definitions.hex_7d.hex_88.Def_MIPRE_Foundations_Cost_TreeBits
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
import Definitions.hex_0f.hex_bc.Def_MIPRE_Foundations_Cost_Growth
import Definitions.hex_0c.hex_e6.Def_MIPRE_Cslib_Foundations_Data_RelatesInSteps
import Definitions.hex_7d.hex_23.Def_MIPRE_Cslib_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_30.hex_06.Def_MIPRE_TM_MultiInput_Deterministic
import Definitions.hex_ea.hex_26.Def_MIPRE_TM_CookLevin_Local
import Definitions.hex_21.hex_e1.Def_MIPRE_Foundations_SAT_Tseitin
import Definitions.hex_24.hex_4a.Def_MIPRE_TM_CookLevin_Tableau
import Definitions.hex_ce.hex_39.Def_MIPRE_TM_Interp_Instr
import Definitions.hex_da.hex_04.Def_MIPRE_TM_Interp_Machine
import Definitions.hex_31.hex_4c.Def_MIPRE_TM_CookLevin_Layout
import Definitions.hex_37.hex_8e.Def_MIPRE_TM_CookLevin_FieldFml
import Definitions.hex_8b.hex_c7.Def_MIPRE_TM_CookLevin_Kinds
import Definitions.hex_17.hex_56.Def_MIPRE_TM_CookLevin_Families
import Definitions.hex_e7.hex_e7.Def_MIPRE_TM_CookLevin_Window
import Definitions.hex_3f.hex_59.Def_MIPRE_TM_CookLevin_FamilyFml
import Definitions.hex_09.hex_a8.Def_MIPRE_TM_Interp_Tape
import Definitions.hex_ef.hex_93.Def_MIPRE_TM_Interp_Reach
import Definitions.hex_b8.hex_9a.Def_MIPRE_TM_Interp_Routines
import Definitions.hex_17.hex_7c.Def_MIPRE_TM_Interp_Repr
import Definitions.hex_6a.hex_ba.Def_MIPRE_TM_Interp_CopyTree
import Definitions.hex_c5.hex_55.Def_MIPRE_TM_Interp_GetEnv
import Definitions.hex_64.hex_6d.Def_MIPRE_TM_Interp_Desc
import Definitions.hex_15.hex_83.Def_MIPRE_TM_Interp_Step
import Definitions.hex_fd.hex_a2.Def_MIPRE_TM_Interp_InputRoutines
import Definitions.hex_b4.hex_e3.Def_MIPRE_TM_Interp_Run
import Definitions.hex_03.hex_61.Def_MIPRE_Foundations_SAT_Table
import Definitions.hex_85.hex_ba.Def_MIPRE_TM_CookLevin_Params
import Definitions.hex_e5.hex_53.Def_MIPRE_TM_CookLevin_AnsEnd
import Definitions.hex_6f.hex_50.Def_MIPRE_TM_CookLevin_Index
import Definitions.hex_f6.hex_3c.Def_MIPRE_TM_CookLevin_Describer
import Definitions.hex_57.hex_97.Def_MIPRE_TM_CookLevin_LayoutProg
import Definitions.hex_8e.hex_5b.Def_MIPRE_TM_CookLevin_FieldProg
import Definitions.hex_ef.hex_fb.Def_MIPRE_TM_CookLevin_FamilyProg
import Definitions.hex_2d.hex_7b.Def_MIPRE_TM_CookLevin_DescProg
import Definitions.hex_ab.hex_fd.Def_MIPRE_TM_CookLevin_Semantics
import Definitions.hex_5d.hex_26.Def_MIPRE_TM_CookLevin_Correct
import Definitions.hex_21.hex_5e.Def_MIPRE_TM_CookLevin_Sound
import Definitions.hex_81.hex_b4.Def_MIPRE_TM_CookLevin_Sat
import Definitions.hex_e0.hex_91.Def_MIPRE_TM_CookLevin_Assemble
import Definitions.hex_3f.hex_6e.Def_MIPRE_TM_CookLevin_Link
import Definitions.hex_55.hex_4b.Def_MIPRE_TM_CookLevin_Decoupled
import Definitions.hex_23.hex_7b.Def_MIPRE_TM_CookLevin_DecoupledProg
import Definitions.hex_a7.hex_74.Def_MIPRE_Foundations_SAT_Padding
import Definitions.hex_fb.hex_4d.Def_MIPRE_Foundations_SAT_Rename
import Definitions.hex_e7.hex_04.Def_MIPRE_Foundations_SAT_PowerPadding
import Definitions.hex_16.hex_a3.Def_MIPRE_TM_CookLevin_Padded
import Definitions.hex_b9.hex_ac.Def_MIPRE_Foundations_SAT_GatePadding
import Definitions.hex_bf.hex_ce.Def_MIPRE_TM_CookLevin_ExactPadding
import Definitions.hex_7e.hex_14.Def_MIPRE_TM_CookLevin_PaddingParams
import Definitions.hex_37.hex_17.Def_MIPRE_TM_CookLevin_PcpParameters
import Theorems.hex_d4.hex_70.Thm_MIPRE_TM_CookLevin_Pad_fieldDegree_le
import Theorems.hex_99.hex_0b.Thm_MIPRE_TM_CookLevin_Pad_outerDim_polynomial
import Theorems.hex_8c.hex_ba.Thm_MIPRE_TM_CookLevin_Pad_pcpParams_outer

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.TM.CookLevin.Pad
section
open SAT Cost Desc Polynomial
theorem esize_bitBlocks_le (l : List BitStr) (k : ℕ) (h : ∀ b ∈ l, b.length = k) :
    esize l ≤ (4 * k + 2) * l.length + 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := esize_bitStr_le b
    rw [h b (by simp)] at hb
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [esize_list_cons, List.length_cons]
    nlinarith
end
end MIPRE.TM.CookLevin.Pad

namespace MIPRE.TM.CookLevin.Pad
section
open SAT Cost Desc Polynomial
theorem esize_view_le (P : PcpParams) (z ev : List BitStr) (h : ViewFormat P z ev) :
    esize (z, ev) ≤ (4 * P.k + 2) * (2 * P.m' + 6) + 3 := by
  have hz := esize_bitBlocks_le z P.k h.width_z
  have he := esize_bitBlocks_le ev P.k h.width_ev
  rw [h.length_z] at hz
  rw [h.length_ev] at he
  rw [esize_prod]
  nlinarith
end
end MIPRE.TM.CookLevin.Pad

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.TM.CookLevin.Pad
open SAT Cost Desc Polynomial
theorem _root_.solution : ∃ B : Polynomial ℕ, ∀ D n T Q σ x y z ev,
    Valid D n T Q σ x y → ViewFormat (pcpParams n T Q σ) z ev →
      esize (pcpInput D n T Q σ x y z ev) ≤ B.eval (LOf n T Q σ) := by
  obtain ⟨R, hR⟩ := outerDim_polynomial
  set K : Polynomial ℕ := 2 * ((X + R + 3) ^ 2 + R) + 7 with hK
  refine ⟨25 * X + 16 + (4 * K + 2) * (2 * R + 6), ?_⟩
  intro D n T Q σ x y z ev hV hf
  have hd := esize_descInput_le D n T Q σ x y hV
  have hv := esize_view_le (pcpParams n T Q σ) z ev hf
  have hm : (pcpParams n T Q σ).m' ≤ R.eval (LOf n T Q σ) := by
    rw [pcpParams_outer]
    exact hR n T Q σ
  have hk : (pcpParams n T Q σ).k ≤ K.eval (LOf n T Q σ) := by
    have h1 := fieldDegree_le n T Q σ
    have hQ : Q ≤ LOf n T Q σ := by unfold LOf; omega
    have ho := hR n T Q σ
    have h2 : (Q + outerDim n T Q σ + 3) ^ 2 ≤ (LOf n T Q σ + R.eval (LOf n T Q σ) + 3) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    change fieldDegree n T Q σ ≤ _
    simp only [hK, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  have hprod := Nat.mul_le_mul
    (show 4 * (pcpParams n T Q σ).k + 2 ≤ 4 * K.eval (LOf n T Q σ) + 2 by omega)
    (show 2 * (pcpParams n T Q σ).m' + 6 ≤ 2 * R.eval (LOf n T Q σ) + 6 by omega)
  change esize (((D, n, T, Q, σ), x, y) : DescInput) + esize (z, ev) + 1 ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  omega
end MIPRE.TM.CookLevin.Pad

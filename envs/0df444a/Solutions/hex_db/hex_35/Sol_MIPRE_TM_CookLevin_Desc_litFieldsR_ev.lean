-- Prove2me | solution 1 for MIPRE.TM.CookLevin.Desc.litFieldsR_ev
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T02:31:53.534442+00:00
-- url     : https://prove2.me/submissions/af5df04b-4679-4856-a617-49b646ee22a7

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/TM/CookLevin/FieldProg.lean (solution of MIPRE.TM.CookLevin.Desc.litFieldsR_ev);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Polynomial.Eval.Defs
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
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_6d.hex_a3.Def_MIPRE_Foundations_Cost_Unary
import Definitions.hex_c1.hex_87.Def_MIPRE_Foundations_Cost_Numeric_B
import Definitions.hex_c0.hex_90.Def_MIPRE_Foundations_Cost_Codable_B
import Definitions.hex_c1.hex_5a.Def_MIPRE_Foundations_Cost_Binary
import Definitions.hex_90.hex_72.Def_MIPRE_Foundations_SAT_Formula
import Definitions.hex_f5.hex_ea.Def_MIPRE_Foundations_SAT_FmlLib
import Definitions.hex_bd.hex_d3.Def_MIPRE_Foundations_SAT_Flatten
import Definitions.hex_a4.hex_e6.Def_MIPRE_Foundations_Cost_Reader
import Definitions.hex_9f.hex_d1.Def_MIPRE_Foundations_SAT_FmlProg
import Definitions.hex_6c.hex_63.Def_MIPRE_Foundations_Cost_Machine_B
import Definitions.hex_54.hex_96.Def_MIPRE_Foundations_Cost_MachineData_B
import Definitions.hex_2a.hex_fd.Def_MIPRE_Foundations_Cost_MachineBound_B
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
import Theorems.hex_0c.hex_40.Thm_MIPRE_TM_CookLevin_Desc_dblR_spec
import Theorems.hex_3d.hex_8e.Thm_MIPRE_TM_CookLevin_Desc_nbitsR_apply
import Theorems.hex_cc.hex_60.Thm_MIPRE_TM_CookLevin_Desc_nbitsR_const

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
theorem getD_bits (k : ℕ) (i : ℕ) : k.bits.getD i false = k.testBit i := by
  rw [Nat.testBit_eq_inth]
  rfl
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
theorem getD_false_cons (bs : BitStr) (k : ℕ) (h : ∀ i, bs.getD i false = k.testBit i) :
    ∀ i, (false :: bs).getD i false = (2 * k).testBit i := by
  intro i
  cases i with
  | zero => rw [List.getD_cons_zero, Nat.testBit_zero]; simp [Nat.mul_mod_right]
  | succ i =>
    rw [List.getD_cons_succ, h i, Nat.testBit_succ]
    congr 1
    omega
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
theorem cstR_apply {w : PolyTimeFun ι Unary} {bs : PolyTimeFun ι BitStr} {i : ι} (k : ℕ)
    (h : ∀ j, (bs i).getD j false = k.testBit j) : cstR w bs i = cst (w i).length k := by
  rw [cstR, ap₁_apply, nbitsR_apply k h, constBitsP_apply, cst, nbits]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
theorem bitsR_spec (k : ℕ) (i : ι) : ∀ j, ((bitsR k : PolyTimeFun ι BitStr) i).getD j false =
    k.testBit j := getD_bits k
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
theorem cstR_zero (w : PolyTimeFun ι Unary) (i : ι) :
    cstR w (bitsR 0) i = cst (w i).length 0 := cstR_apply 0 (bitsR_spec 0 i)
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
theorem cstR_const (w : PolyTimeFun ι Unary) (k : ℕ) (i : ι) :
    cstR w (bitsR k) i = cst (w i).length k := cstR_apply k (bitsR_spec k i)
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
theorem quadR_spec (T : PolyTimeFun ι ℕ) (i : ι) :
    ∀ j, (quadR T i).getD j false = (4 * T i).testBit j := by
  intro j
  have h := getD_false_cons _ _ (dblR_spec T i) j
  rw [show 2 * (2 * T i) = 4 * T i by ring] at h
  exact h
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem flagR_apply (i : ι) : flagR eu b i = flagF (eu i).length Gc (b i).length := by
  rw [flagR, ap₁_apply, Fml.inpF_apply, offR_apply, length_flagOffU, flagF]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem jR_apply (i : ι) : jR eu b i = jF (eu i).length Gc (b i).length := by
  rw [jR, ap₂_apply, fieldP_apply, ap₁_apply, unaryToBin_apply, length_flagOffU, jF]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem twoTbR_apply (i : ι) : twoTbR eu TR i = twoTb (eu i).length Gc (TR i) := by
  rw [twoTbR, nbitsR_apply _ (dblR_spec TR i), length_flagOffU, twoTb]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem lt2TR_apply (i : ι) : lt2TR eu TR b i = lt2TF (eu i).length Gc (TR i) (b i).length := by
  rw [lt2TR, ap₂_apply, ltConstP_apply, jR_apply, twoTbR_apply, lt2TF]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem rR_apply (i : ι) : rR eu TR b i = rF (eu i).length Gc (TR i) (b i).length := by
  rw [rR, ap₃_apply, muxListP_apply, ap₂_apply, subConstBitsP_apply, lt2TR_apply, jR_apply,
    twoTbR_apply, rF]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem pAnsR_apply (i : ι) : pAnsR eu TR b i = pAnsF (eu i).length Gc (TR i) (b i).length := by
  rw [pAnsR, ap₂_apply, addConstBitsP_apply, ap₂_apply, take_apply, ap₁_apply, tail_apply,
    rR_apply, nbitsR_const, length_WU, pAnsF]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem tagR_apply (i : ι) : tagR eu b i =
    muxList (flagF (eu i).length Gc (b i).length) (Fml.field ((b i).length + tagOff) 3)
      (cst 3 0) := by
  simp only [tagR, ap₃_apply, muxListP_apply, ap₂_apply, ap₁_apply, fieldP_apply,
    unaryToBin_apply, cstR_zero, length_threeU, flagR_apply, tagOff, Nat.add_zero]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem tR_apply (i : ι) : tR eu b i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + tOff) (W (eu i).length)) (cst (W (eu i).length) 0) := by
  simp only [tR, ap₃_apply, muxListP_apply, ap₂_apply, fieldP_apply, offR_apply, cstR_zero,
    length_threeU, length_WU, flagR_apply, tOff]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem dR_apply (i : ι) : dR eu TR b i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + dOff (eu i).length) 4)
      (muxList (lt2TF (eu i).length Gc (TR i) (b i).length) (cst 4 5) (cst 4 6)) := by
  simp only [dR, ap₃_apply, muxListP_apply, ap₂_apply, fieldP_apply, offR_apply, cstR_const,
    length_fourU, length_dOffU, flagR_apply, lt2TR_apply]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem pR_apply (i : ι) : pR eu TR b i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + pOff (eu i).length) (W (eu i).length))
      (pAnsF (eu i).length Gc (TR i) (b i).length) := by
  simp only [pR, ap₃_apply, muxListP_apply, ap₂_apply, fieldP_apply, offR_apply, length_WU,
    length_pOffU, flagR_apply, pAnsR_apply]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem vR_apply (i : ι) : vR eu TR b i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + vOff (eu i).length) 3)
      (muxList ((rF (eu i).length Gc (TR i) (b i).length).headD (Fml.const false)) (cst 3 1)
        (cst 3 5)) := by
  simp only [vR, ap₃_apply, muxListP_apply, ap₂_apply, ap₁_apply, fieldP_apply, offR_apply,
    cstR_const, length_threeU, length_vOffU, flagR_apply, headD_apply, rR_apply]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem qR_apply (i : ι) : qR eu b i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + qOff (eu i).length) Qb) (cst Qb 0) := by
  simp only [qR, ap₃_apply, muxListP_apply, ap₂_apply, fieldP_apply, offR_apply, cstR_zero,
    length_QbU, length_qOffU, flagR_apply]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem jsR_apply (k : ℕ) (i : ι) : jsR eu b k i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + jsOff (eu i).length k) (W (eu i).length))
      (cst (W (eu i).length) 0) := by
  simp only [jsR, ap₃_apply, muxListP_apply, ap₂_apply, fieldP_apply, offR_apply, cstR_zero,
    length_WU, length_jsOffU, flagR_apply]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem gR_apply (i : ι) : gR eu b i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + gOff (eu i).length) (Gb Gc)) (cst (Gb Gc) 0) := by
  simp only [gR, ap₃_apply, muxListP_apply, ap₂_apply, fieldP_apply, offR_apply, cstR_zero,
    length_GbU, length_gOffU, flagR_apply]
end
end MIPRE.TM.CookLevin.Desc

namespace MIPRE.TM.CookLevin.Desc
section
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem ansOkR_apply (i : ι) : ansOkR eu TR b i =
    Fml.and (Fml.not (flagF (eu i).length Gc (b i).length))
      (Fml.ltConst (jF (eu i).length Gc (b i).length)
        (nbits (flagOff (eu i).length Gc) (4 * TR i))) := by
  have hquad : nbitsR (flagOffU eu) (quadR TR) i =
      nbits (flagOff (eu i).length Gc) (4 * TR i) := by
    rw [nbitsR_apply _ (quadR_spec TR i), length_flagOffU]
  simp only [ansOkR, ap₂_apply, ap₁_apply, Fml.andF_apply, Fml.notF_apply, ltConstP_apply,
    flagR_apply, jR_apply, hquad]
end
end MIPRE.TM.CookLevin.Desc

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.TM.CookLevin.Desc
open Interp SAT Cost Cost.PolyTimeFun
variable {ι : Type*} [SizedEncoding ι]
variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)
theorem _root_.solution (i : ι) :
    (litFieldsR eu TR b).ev i = litFields (eu i).length Gc (TR i) (b i).length := by
  simp only [FieldsR.ev, litFieldsR, litFields, FieldsF.mk.injEq]
  exact ⟨flagR_apply eu b i, tagR_apply eu b i, tR_apply eu b i, dR_apply eu TR b i,
    pR_apply eu TR b i, vR_apply eu TR b i, qR_apply eu b i, funext fun k => jsR_apply eu b k i,
    gR_apply eu b i, ansOkR_apply eu TR b i⟩
end MIPRE.TM.CookLevin.Desc

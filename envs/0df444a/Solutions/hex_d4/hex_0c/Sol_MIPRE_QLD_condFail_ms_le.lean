-- Prove2me | solution 1 for MIPRE.QLD.condFail_ms_le
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T01:30:41.875983+00:00
-- url     : https://prove2.me/submissions/b09d2fad-dac6-4f14-98c4-d2de352f86c3

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/QLD/WinMS.lean (solution of MIPRE.QLD.condFail_ms_le);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Fin.Basic
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_d9.hex_5d.Def_MIPRE_Background_LIDT_Game
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_a4.hex_49.Def_MIPRE_Background_LIDT_CLGame
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_98.hex_c7.Def_MIPRE_Foundations_RegisterReindex
import Definitions.hex_eb.hex_bf.Def_MIPRE_Foundations_RegisterReindex_B
import Definitions.hex_31.hex_23.Def_MIPRE_LCS_Basic
import Definitions.hex_3c.hex_05.Def_MIPRE_LCS_Common
import Definitions.hex_bb.hex_08.Def_MIPRE_LCS_Measurement
import Definitions.hex_72.hex_95.Def_MIPRE_LCS_Observable
import Definitions.hex_79.hex_ba.Def_MIPRE_LCS_Strategy_ObservableToProjector
import Definitions.hex_0a.hex_36.Def_MIPRE_LCS_NonlocalGame
import Definitions.hex_f4.hex_df.Def_MIPRE_LCS_Pauli
import Definitions.hex_63.hex_d1.Def_MIPRE_LCS_MagicSquare_Strategy
import Definitions.hex_07.hex_e6.Def_MIPRE_LCS_MagicSquare_Game
import Definitions.hex_56.hex_5a.Def_MIPRE_Background_QLD_Game
import Definitions.hex_01.hex_d9.Def_MIPRE_Foundations_Swap
import Definitions.hex_2b.hex_d1.Def_MIPRE_Background_QLD_Win
import Definitions.hex_21.hex_65.Def_MIPRE_Background_QLD_Anticomm
import Definitions.hex_d9.hex_fe.Def_MIPRE_Background_QLD_WinMS
import Theorems.hex_9e.hex_7a.Thm_MIPRE_POVM_posSemidef
import Theorems.hex_a2.hex_c3.Thm_MIPRE_bornProb_nonneg
import Theorems.hex_25.hex_46.Thm_MIPRE_sum_bornProb_mapA
import Theorems.hex_19.hex_c5.Thm_MIPRE_sum_bornProb_mapB

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE
noncomputable section
open Finset Matrix Kronecker
open scoped ComplexOrder MatrixOrder
variable {X Y A B C dA dB : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [DecidableEq C] [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
variable {G : Game X Y A B} {ψ : dA × dB → ℂ} {MA : X → POVM A dA} {MB : Y → POVM B dB}
omit [Fintype X] [Fintype Y] [DecidableEq C] in
/-- **Relabelling both players' outcomes is data processing on the Born distribution.** A
weighted sum over the relabelled outcome pairs is the same weighted sum over the original pairs,
with the weights pulled back. This is what says the *value* of a relabelled strategy is at least
the value of the original one whenever the relabelled decider is more permissive. -/
theorem sum_weight_bornProb_map {A' B' : Type*} [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] (NA : POVM A dA) (NB : POVM B dB) (φA : A → A') (φB : B → B')
    (w : A' → B' → ℝ) :
    ∑ a', ∑ b', w a' b' * bornProb ψ (((NA.map φA).mats a').val) (((NB.map φB).mats b').val)
      = ∑ a, ∑ b, w (φA a) (φB b) * bornProb ψ ((NA.mats a).val) ((NB.mats b).val) := by
  classical
  rw [Finset.sum_congr rfl fun a' (_ : a' ∈ univ) =>
    sum_bornProb_mapB (ψ := ψ) (((NA.map φA).mats a').val) NB φB (w a')]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b (_ : b ∈ univ) =>
    sum_bornProb_mapA (ψ := ψ) NA φA ((NB.mats b).val) fun a' => w a' (φB b)]
  exact Finset.sum_comm
end
end MIPRE

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.QLD
open Finset MIPRE MIPRE.LCS.MagicSquare
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
variable {hm : m ∣ Fintype.card F} {ψ : dA × dB → ℂ}
  {MA : Question F m → POVM (Answer F m d) dA} {MB : Question F m → POVM (Answer F m d) dB}
theorem _root_.solution (ω : Omega F m) (x y : layout.Question)
    (hD : ∀ a b : Answer F m d, accepts hm (msQ ω x) (msQ ω y) a b = true →
      game.accepts x y (msAns x a) (msAns y b) = true) :
    condFail nonlocalGame ψ (msPOVM MA ω) (msPOVM MB ω) x y
      ≤ condFail (qldGame hm) ψ MA MB (msQ ω x) (msQ ω y) := by
  classical
  have hwin : condWin (qldGame hm) ψ MA MB (msQ ω x) (msQ ω y)
      ≤ condWin nonlocalGame ψ (msPOVM MA ω) (msPOVM MB ω) x y := by
    rw [condWin, condWin, msPOVM, msPOVM,
      sum_weight_bornProb_map (ψ := ψ) (MA (msQ ω x)) (MB (msQ ω y)) (msAns x) (msAns y)
        fun A B => if nonlocalGame.D x y A B then (1 : ℝ) else 0]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have h0 : 0 ≤ bornProb ψ (((MA (msQ ω x)).mats a).val) (((MB (msQ ω y)).mats b).val) :=
      bornProb_nonneg ψ ((MA (msQ ω x)).posSemidef a) ((MB (msQ ω y)).posSemidef b)
    refine mul_le_mul_of_nonneg_right ?_ h0
    by_cases h : (qldGame hm).D (msQ ω x) (msQ ω y) a b = true
    · rw [if_pos h, if_pos (show nonlocalGame.D x y (msAns x a) (msAns y b) = true from hD a b h)]
    · rw [if_neg h]
      split_ifs <;> norm_num
  rw [condFail, condFail]
  linarith
end MIPRE.QLD

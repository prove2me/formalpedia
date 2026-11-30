-- Prove2me | solution 1 for BN.M_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:46:29.890991+00:00
-- url     : https://prove2.me/submissions/10092647-b925-4852-9378-a573a3cbcd32

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_75.hex_28.Thm_BN_laplacianCoeff_nonneg
import Theorems.hex_aa.hex_1e.Thm_BN_M_apply
import Theorems.hex_5b.hex_7c.Thm_BN_M_apply_of_ne
import Theorems.hex_91.hex_fa.Thm_BN_IsCompletelyPositive_isHermitian
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
namespace BN
theorem _root_.solution {X : Matrix n n ℝ} (hX : X.PosSemidef) (i j : n) : 0 ≤ M X i j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [M_apply]
    refine add_nonneg (mul_self_nonneg _) (sum_nonneg fun p _ ↦ sum_nonneg fun q _ ↦ ?_)
    exact mul_nonneg (laplacianCoeff_nonneg X p q)
      (by simpa [vecMulVec_apply] using mul_self_nonneg ((e p - e q) i))
  · have hS : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
    rw [M_apply_of_ne X hS hij]
    exact sq_nonneg _
end BN

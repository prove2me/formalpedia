-- Prove2me | solution 2 for GlobalTheory.TwV.DelA.upper_inv_diag
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:33:33.965911+00:00
-- url     : https://prove2.me/submissions/b29ea0ad-6876-4264-8b09-06ef2acb101c

import Mathlib
import Definitions.hex_3a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SgRevNeZero
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly
import Definitions.hex_25.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OddTwistedFrameDetFunctionMulUpperTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hU : ∀ r s, s < r → M r s = 0) (hd : ∀ r, M r r ≠ 0) :
    (∀ r s, s < r → M⁻¹ r s = 0) ∧ ∀ r, M⁻¹ r r = (M r r)⁻¹ := by
  have hB : M.BlockTriangular id := fun r s hsr => hU r s hsr
  have hdet : IsUnit M.det := by
    rw [Matrix.det_of_upperTriangular hB]
    exact (Finset.prod_ne_zero_iff.2 fun r _ => hd r).isUnit
  letI := M.invertibleOfIsUnitDet hdet
  have hBi : M⁻¹.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hB
  refine ⟨fun r s hsr => hBi hsr, fun r => ?_⟩
  have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul M hdet) r) r
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single r] at h1
  · exact eq_inv_of_mul_eq_one_left h1
  · intro s _ hsr
    rcases lt_or_gt_of_ne hsr with h | h
    · simp [hBi h]
    · simp [hU s r h]
  · simp

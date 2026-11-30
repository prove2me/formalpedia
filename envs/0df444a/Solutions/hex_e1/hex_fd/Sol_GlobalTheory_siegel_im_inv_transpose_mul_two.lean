-- Prove2me | solution 1 for GlobalTheory.siegel_im_inv_transpose_mul_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:29:39.684131+00:00
-- url     : https://prove2.me/submissions/ee883bac-5ef3-4e25-b062-fa4f6d081fcd

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_1e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelImagInverseIdentity
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {g : ℕ} (T : Matrix (Fin g) (Fin g) ℂ) (hT : GlobalTheory.IsSiegel T) :
    ((T.map fun t => (t.im : ℂ))⁻¹)ᵀ * ((2 : ℂ) • T.map fun t => (t.im : ℂ)) = 2 := by
  have hP : (T.map Complex.im).PosDef := hT.2
  have hY : (T.map fun t => (t.im : ℂ)) = (T.map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ) := by
    ext i j; simp
  have hdet : (T.map fun t => (t.im : ℂ)).det ≠ 0 := by
    rw [hY, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (Complex.ofReal_ne_zero).2 hP.det_pos.ne'
  have hsym : (T.map fun t => (t.im : ℂ))ᵀ = T.map fun t => (t.im : ℂ) := by
    have h1 : (T.map Complex.im)ᵀ = T.map Complex.im := by
      have := hP.1
      ext i j
      have := congrFun (congrFun this i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hY, ← Matrix.transpose_map, h1]
  rw [Matrix.transpose_nonsing_inv, hsym, Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
  ext i j
  simp [Matrix.one_apply, Matrix.ofNat_apply]
end GlobalTheory

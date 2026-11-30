-- Prove2me | solution 1 for PI.DvRows.archimedean_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:36:56.853688+00:00
-- url     : https://prove2.me/submissions/d3f30067-d19b-4477-9709-4bdd7bcf6f06

import Mathlib
import Definitions.hex_3a.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_Pieces
import Definitions.hex_38.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionRows_MulVecInjectiveOfKer
import Theorems.hex_87.hex_29.Thm_PI_DvRows_GramDeterminantPositive_pd_det_real
import Theorems.hex_13.hex_6d.Thm_PI_DvRows_GramDeterminantPositive_gram_block
import Theorems.hex_bd.hex_40.Thm_PI_DvRows_GramDeterminantPositive_gramPl_eq
import Theorems.hex_47.hex_a6.Thm_PI_DvRows_GramDeterminantPositive_map_det_of
import Theorems.hex_47.hex_6f.Thm_PI_DvRows_GramDeterminantPositive_sigma_hmatrix
import Theorems.hex_a8.hex_e9.Thm_PI_DvRows_GramDeterminantPositive_rhoGram_det
import Theorems.hex_bb.hex_f3.Thm_PI_DvRows_GramDeterminantPositive_sum_piv
import Theorems.hex_94.hex_27.Thm_PI_DvRows_GramDeterminantPositive_gramPl_posDef
import Theorems.hex_90.hex_f2.Thm_PI_DvRows_GramDeterminantPositive_log_abs_norm
import Theorems.hex_8e.hex_73.Thm_PI_DvRows_GramDeterminantPositive_cmat_rho_range
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.DvRows
open NumberField Formalism.BasicNotions PI.Dv GramDeterminantPositive Matrix
namespace PI.DvRows
theorem _root_.solution : ArchIdentity := by
  intro K _ _ _ _ _ A e n h hyp U hU k d u z y hli hspan hu hy hyr hyU
  obtain ⟨_, hP, _, hC1, hC2, hC3⟩ := hyp
  have hX : ∀ v, IsUnit (A.X v).det := hP.1.1
  have he : e * e = e := hP.2.2.1
  have hu_li : LinearIndependent K u := by
    have := hli.comp (Fin.castAdd d) (Fin.castAdd_injective k d)
    convert this using 1
    funext i; simp
  set Hm : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => h (y i) (z j) with hHm
  have hv : ∀ v : InfinitePlace K,
      Real.log (Formalism.HN.gramPl A.b A.X v (Fin.append u z)).det.re -
        Real.log (Formalism.HN.gramPl A.b A.X v u).det.re +
        Real.log (Formalism.HN.gramPl A.b A.X (piv v) y).det.re = 2 * Real.log ‖v.embedding Hm.det‖ := by
    intro v
    set Uc := (A.X v)⁻¹ * cmat A v.embedding u with hUc
    set Zc := (A.X v)⁻¹ * cmat A v.embedding z with hZc
    set Ac := (A.X v)⁻¹ * cmat A (rho v.embedding) y with hAc
    set Wc := (A.X v)⁻¹ * cmat A v.embedding (Fin.append u z) with hWc
    have hAU : Acᴴ * Uc = 0 := by
      rw [hAc, hUc, ← sigma_hmatrix A h hC3]
      ext i j
      simp only [of_apply, Matrix.zero_apply]
      rw [hyU i (u j) (hu ▸ Submodule.subset_span ⟨j, rfl⟩), map_zero]
    obtain ⟨T0, hT0⟩ := cmat_rho_range A e he hC2 v.embedding (Fin.append u z) hspan y hyr
    have hB : fromCols Uc Zc = Wc.submatrix id finSumFinEquiv := by
      ext i j; rcases j with j | j <;> simp [hUc, hZc, hWc, cmat, Matrix.mul_apply]
    have hT : Ac = fromCols Uc Zc * T0.submatrix finSumFinEquiv id := by
      rw [hB, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hAc, hWc, hT0, Matrix.mul_assoc]
    have hgu := pd_det_real (gramPl_posDef A v (hX v) u hu_li)
    have hgw := pd_det_real (gramPl_posDef A v (hX v) _ hli)
    have hgy := pd_det_real (gramPl_posDef A (piv v) (hX _) y hy)
    have hUU : Ucᴴ * Uc = Formalism.HN.gramPl A.b A.X v u := by rw [gramPl_eq]
    have hg : (Ucᴴ * Uc).det ≠ 0 := by
      rw [hUU, hgu.1]; exact_mod_cast hgu.2.ne'
    have key := gram_block Uc Zc Ac _ hT hAU hg
    have hBB : ((fromCols Uc Zc)ᴴ * fromCols Uc Zc).det =
        (Formalism.HN.gramPl A.b A.X v (Fin.append u z)).det := by
      rw [hB, gramPl_eq, ← hWc]
      have : (Wc.submatrix id finSumFinEquiv)ᴴ * Wc.submatrix id finSumFinEquiv =
          (Wcᴴ * Wc).submatrix finSumFinEquiv finSumFinEquiv := by
        ext p q; simp [Matrix.mul_apply, conjTranspose_apply]
      rw [this, det_submatrix_equiv_self]
    have hAA : (Acᴴ * Ac).det = (Formalism.HN.gramPl A.b A.X (piv v) y).det := by
      rw [hAc]; exact rhoGram_det A h hC1 hC3 v y
    have hAZ : (Acᴴ * Zc).det = v.embedding Hm.det := by
      rw [hAc, hZc, ← sigma_hmatrix A h hC3, hHm, map_det_of]
    rw [hUU, hBB, hAA, hAZ, hgu.1, hgy.1, hgw.1, Complex.star_def, Complex.mul_conj'] at key
    set p := v.embedding Hm.det
    have key' : (Formalism.HN.gramPl A.b A.X v u).det.re * ‖p‖ ^ 2 =
        (Formalism.HN.gramPl A.b A.X (piv v) y).det.re *
          (Formalism.HN.gramPl A.b A.X v (Fin.append u z)).det.re := by
      exact_mod_cast key
    have hp : 0 < ‖p‖ := by
      by_contra hp0
      have : ‖p‖ = 0 := le_antisymm (not_lt.1 hp0) (norm_nonneg _)
      rw [this] at key'
      have := mul_pos hgy.2 hgw.2
      nlinarith
    have hl := congrArg Real.log key'
    rw [Real.log_mul hgu.2.ne' (by positivity), Real.log_mul hgy.2.ne' hgw.2.ne', Real.log_pow] at hl
    push_cast at hl
    linarith
  have hsum : ∑ v, Real.log (Formalism.HN.gramPl A.b A.X v (Fin.append u z)).det.re -
        ∑ v, Real.log (Formalism.HN.gramPl A.b A.X v u).det.re +
        ∑ v, Real.log (Formalism.HN.gramPl A.b A.X v y).det.re =
      ∑ v : InfinitePlace K, 2 * Real.log ‖v.embedding Hm.det‖ := by
    rw [← sum_piv (fun v => Real.log (Formalism.HN.gramPl A.b A.X v y).det.re), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hv v
  rw [hsum]
  by_cases hD : Hm.det = 0
  · rw [hD]; simp [Algebra.norm_zero]
  · rw [log_abs_norm _ hD]
end PI.DvRows

-- Prove2me | solution 1 for RootFieldNumerics.matStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:52:39.377318+00:00
-- url     : https://prove2.me/submissions/437d5246-2ef4-4e84-9006-8d29306ac713

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_96.hex_56.Def_Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq
import Theorems.hex_63.hex_71.Thm_RootFieldNumerics_MS_jac
import Theorems.hex_87.hex_a1.Thm_RootFieldNumerics_MS_det_head
import Theorems.hex_98.hex_90.Thm_RootFieldNumerics_MS_gram_sub
import Theorems.hex_31.hex_00.Thm_RootFieldNumerics_MS_norm_det_eq
import Theorems.hex_f4.hex_61.Thm_RootFieldNumerics_MS_sum_grLog
import Theorems.hex_ed.hex_c2.Thm_RootFieldNumerics_MS_sum_Iic
import Theorems.hex_5c.hex_99.Thm_RootFieldNumerics_MS_blocks
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_8a.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_leadMinor_pos_of_posDef
import Theorems.hex_eb.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_leadMinor_size_zero
import Theorems.hex_17.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_leadMinor_transpose
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open MS
namespace RootFieldNumerics
theorem _root_.solution : MatStep := by
  intro p q Γ Γ' M Q L hΓ hΓ' h hL
  set S : Matrix (Fin (p + q)) (Fin (p + q)) ℂ := diagonal fun a => (sigForm (p + q) p a : ℂ) with hSd
  set P := Q.map (starRingEnd ℂ) with hP
  have hPQ : Qᵀ = Pᴴ := by
    ext a b
    simp [hP]
  have hC : Γ'ᵀ.PosDef := hΓ'.transpose
  set C := Γ'ᵀ with hCd
  have hCu : IsUnit C.det := (isUnit_iff_isUnit_det _).1 hC.isUnit
  have hS : S * S = 1 := by
    rw [hSd, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    unfold sigForm
    split_ifs <;> simp
  have hSH : Sᴴ = S := by
    rw [hSd, diagonal_conjTranspose]
    congr 1
    funext a
    simp
  rw [hPQ] at h
  obtain ⟨b1, b2, b3⟩ := blocks hCu hS h
  have hqN : q ≤ p + q := by omega
  let fl : Fin q → Fin (p + q) := Fin.castLE hqN
  let fr : Fin p → Fin (p + q) := fun a => ⟨q + a, by omega⟩
  set g := perMat Q L with hg
  have gl : g.submatrix id fl = (S * Pᴴ).submatrix id Fin.rev := by
    ext a b
    have : (⟨q - 1 - b, by omega⟩ : Fin q) = b.rev := Fin.ext (by simp [Fin.val_rev]; omega)
    simp [hg, perMat, fl, hSd, ← hPQ, this]
  have gr : g.submatrix id fr = L := by
    ext a b
    simp [hg, perMat, fr]
  set B : Matrix (Fin q) (Fin q) ℂ := C⁻¹.submatrix Fin.rev Fin.rev with hB
  have hBp : B.PosDef := hC.inv.submatrix Fin.rev_injective
  set X : Matrix (Fin q) (Fin p) ℂ := (P * L).submatrix Fin.rev id with hX
  have FourierUniquenessMirabolic : (gramOf (sigForm (p + q) p) g).submatrix fl fl = -B := by
    rw [gram_sub, gl, ← hSd]
    show ((S * Pᴴ)ᴴ * S * (S * Pᴴ)).submatrix Fin.rev Fin.rev = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hSH,
      Matrix.mul_assoc P S S, hS, Matrix.mul_one, ← Matrix.mul_assoc, b2]
    rfl
  have WeakApproximationGL : (gramOf (sigForm (p + q) p) g).submatrix fl fr = X := by
    rw [gram_sub, gl, gr, ← hSd]
    show ((S * Pᴴ)ᴴ * S * L).submatrix Fin.rev id = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hSH, Matrix.mul_assoc P S S, hS, Matrix.mul_one]
  have G21 : (gramOf (sigForm (p + q) p) g).submatrix fr fl = Xᴴ := by
    rw [← WeakApproximationGL, gram_sub, gram_sub, ← hSd, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hSH,
      Matrix.mul_assoc]
  have hBi : B⁻¹ = C.submatrix Fin.rev Fin.rev := by
    refine inv_eq_right_inv ?_
    rw [hB, ← submatrix_mul _ _ _ _ _ Fin.rev_bijective, nonsing_inv_mul _ hCu]
    exact submatrix_one _ Fin.rev_injective
  have G22 : (gramOf (sigForm (p + q) p) g).submatrix fr fr = Γ - Xᴴ * B⁻¹ * X := by
    rw [gram_sub, gr, ← hSd, ← h, hBi, hX, conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Fin.rev_bijective,
      ← submatrix_mul _ _ _ _ _ Fin.rev_bijective, submatrix_id_id, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · have : Lᴴ * (Mᴴ * Γ * M) * L = (M * L)ᴴ * Γ * (M * L) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [this, hL]
      simp
    · simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hBu : IsUnit B.det := (isUnit_iff_isUnit_det _).1 hBp.isUnit
  have lmq : ‖C.det‖ = leadMinor Γ' q := by
    rw [← leadMinor_transpose, ← norm_det_eq hC le_rfl]
    rfl
  have low : ∀ k (hk : k ≤ q), ‖(B.submatrix (Fin.castLE hk) (Fin.castLE hk)).det‖ =
      leadMinor Γ' (q - k) / leadMinor Γ' q := by
    intro k hk
    have e1 : q - k + k = q := by omega
    have j := congrArg norm (jac C hCu (finSumFinEquiv.trans (finCongr e1)))
    have e2 : (C⁻¹.submatrix (fun b => (finSumFinEquiv.trans (finCongr e1)) (.inr b))
        fun b => (finSumFinEquiv.trans (finCongr e1)) (.inr b)).submatrix Fin.revPerm Fin.revPerm =
        B.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
      ext a b
      simp only [hB, submatrix_apply]
      have : ∀ a : Fin k, (finSumFinEquiv.trans (finCongr e1)) (Sum.inr (Fin.revPerm a)) = (Fin.castLE hk a).rev :=
        fun a => Fin.ext (by have := a.2; simp [Fin.val_rev]; omega)
      rw [this, this]
    have e3 : (C.submatrix (fun b => (finSumFinEquiv.trans (finCongr e1)) (.inl b))
        fun b => (finSumFinEquiv.trans (finCongr e1)) (.inl b)) =
        C.submatrix (Fin.castLE (Nat.sub_le q k)) (Fin.castLE (Nat.sub_le q k)) := by
      ext a b
      simp only [submatrix_apply]
      congr 1
    rw [norm_mul, lmq, e3, norm_det_eq hC, leadMinor_transpose, ← det_submatrix_equiv_self Fin.revPerm, e2] at j
    rw [← j, mul_div_cancel_left₀ _ (leadMinor_pos_of_posDef hΓ' le_rfl).ne']
  have dlow : ∀ k, k ≤ q → ‖(gramHead (sigForm (p + q) p) k g).det‖ = leadMinor Γ' (q - k) / leadMinor Γ' q := by
    intro k hk
    rw [det_head _ _ (headEquiv (hk.trans hqN)), ← low k hk]
    have : ((gramOf (sigForm (p + q) p) g).submatrix (fun a => (headEquiv (hk.trans hqN) a).1)
        fun a => (headEquiv (hk.trans hqN) a).1) = -B.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
      show _ = (-B).submatrix (Fin.castLE hk) (Fin.castLE hk)
      rw [← FourierUniquenessMirabolic]
      rfl
    rw [this, det_neg, norm_mul]
    simp
  have dhigh : ∀ m, m ≤ p → ‖(gramHead (sigForm (p + q) p) (q + m) g).det‖ = leadMinor Γ m / leadMinor Γ' q := by
    intro m hm
    have hle : q + m ≤ p + q := by omega
    rw [det_head _ _ (finSumFinEquiv.trans (headEquiv hle))]
    have : ((gramOf (sigForm (p + q) p) g).submatrix (fun a => ((finSumFinEquiv.trans (headEquiv hle)) a).1)
        fun a => ((finSumFinEquiv.trans (headEquiv hle)) a).1) =
        fromBlocks (-B) (X.submatrix id (Fin.castLE hm)) (Xᴴ.submatrix (Fin.castLE hm) id)
          ((Γ - Xᴴ * B⁻¹ * X).submatrix (Fin.castLE hm) (Fin.castLE hm)) := by
      rw [← FourierUniquenessMirabolic, ← G22, ← G21, ← WeakApproximationGL]
      ext (a | a) (b | b) <;> rfl
    have hnB : IsUnit (-B).det := by
      rw [det_neg]
      exact (isUnit_neg_one.pow _).mul hBu
    let _i := invertibleOfIsUnitDet _ hnB
    have hi : ⅟(-B) = -B⁻¹ := by
      rw [invOf_eq_nonsing_inv]
      refine inv_eq_right_inv ?_
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, mul_nonsing_inv _ hBu]
    have e4 : (Γ - Xᴴ * B⁻¹ * X).submatrix (Fin.castLE hm) (Fin.castLE hm) -
        Xᴴ.submatrix (Fin.castLE hm) id * -B⁻¹ * X.submatrix id (Fin.castLE hm) =
        Γ.submatrix (Fin.castLE hm) (Fin.castLE hm) := by
      ext a b
      simp [mul_apply]
    have e5 := low q le_rfl
    rw [Nat.sub_self, leadMinor_size_zero] at e5
    have e6 : ‖B.det‖ = 1 / leadMinor Γ' q := e5
    rw [this, det_fromBlocks₁₁, hi, e4, norm_mul, norm_det_eq hΓ, det_neg, norm_mul, e6]
    simp [div_eq_inv_mul]
  have hNp : p + q - p = q := by omega
  have lq := leadMinor_pos_of_posDef hΓ' (le_refl q)
  refine ⟨⟨?_, ?_⟩, fun i => ?_, fun a b => ?_⟩
  · have e := dhigh p le_rfl
    have hne : (gramHead (sigForm (p + q) p) (q + p) g).det ≠ 0 := by
      rw [← norm_ne_zero_iff, e]
      exact (div_pos (leadMinor_pos_of_posDef hΓ le_rfl) lq).ne'
    rw [det_head _ _ (Equiv.subtypeUnivEquiv fun a => by have := a.2; omega).symm] at hne
    have e2 : (gramOf (sigForm (p + q) p) g).det ≠ 0 := hne
    rw [gramOf, det_mul] at e2
    exact (right_ne_zero_of_mul e2).isUnit
  · rw [hNp]
    have : -gramHead (sigForm (p + q) p) q g = B.submatrix (headEquiv hqN).symm (headEquiv hqN).symm := by
      rw [← neg_neg B, ← FourierUniquenessMirabolic]
      rfl
    rw [this]
    exact hBp.submatrix (headEquiv hqN).symm.injective
  · have hi := i.2
    rw [sum_Iic, sum_grLog hΓ hΓ' _ hi, stepPot, hNp]
    have d0 := dlow q le_rfl
    rw [Nat.sub_self, leadMinor_size_zero] at d0
    split_ifs with h1
    · rw [gramLog, gramLog, dhigh _ h1, d0, Real.log_div (leadMinor_pos_of_posDef hΓ h1).ne' lq.ne',
        Real.log_div one_ne_zero lq.ne', Real.log_one]
      ring
    · have d1 := dhigh p le_rfl
      rw [add_comm q p] at d1
      rw [gramLog, gramLog, gramLog, d1, d0, dlow _ (by omega), Real.log_div (leadMinor_pos_of_posDef hΓ le_rfl).ne' lq.ne',
        Real.log_div one_ne_zero lq.ne', Real.log_one,
        Real.log_div (leadMinor_pos_of_posDef hΓ' (Nat.sub_le _ _)).ne' lq.ne',
        show q - (i + 1 - p) = p + q - (i + 1) by omega]
      ring
  · by_cases hb : (b : ℕ) < q
    · have e1 : (M * g) a b = (M * g.submatrix id fl) a ⟨b, hb⟩ := rfl
      have e2 : M * (S * Pᴴ).submatrix id Fin.rev = (M * (S * Pᴴ)).submatrix id Fin.rev := rfl
      rw [e1, gl, e2, ← Matrix.mul_assoc, b1, if_neg (by omega)]
      rfl
    · have hb2 := b.2
      have e0 : b = fr ⟨b - q, by omega⟩ := Fin.ext (by simp [fr]; omega)
      have e1 : (M * g) a b = (M * g.submatrix id fr) a ⟨b - q, by omega⟩ := by
        conv_lhs => rw [e0]
        rfl
      rw [e1, gr, hL, one_apply]
      simp only [Fin.ext_iff]
      congr 1
      apply propext
      omega
end RootFieldNumerics

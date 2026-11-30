-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.geo_gram_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:31:46.7619+00:00
-- url     : https://prove2.me/submissions/38053b03-9f10-4fb1-9077-c8e7cf686ace

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Theorems.hex_7b.hex_41.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_cast
import Theorems.hex_e2.hex_e3.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_last
import Theorems.hex_2b.hex_1e.Thm_Formalism_MainNotions_BridgeLemma_geo_X_X
import Theorems.hex_52.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_geo_castLE_eq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_2e.hex_88.Thm_Formalism_MainNotions_BridgeLemma_geo_Z_det
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E} {j : ℕ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') (hj : j ≤ r + 1)
    (hcase : (j ≤ r ∧ Dl F F' j ≠ 0) ∨ (j = r + 1 ∧ Gflag F F' ≠ 0)) :
    IsUnit (geoGram (geoV F F' hj)).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  apply hw0
  have rowL : ∀ a : Fin j, ∑ c, S.hT (F.fvec (Fin.castLE hj a)) (F.fvec (Fin.castLE hj c)) * w (Sum.inl c) +
      ∑ c, S.hT (F.fvec (Fin.castLE hj a)) (F'.fvec (Fin.castLE hj c)) * w (Sum.inr c) = 0 := by
    intro a
    have e := congrFun hw (Sum.inl a)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at e
    exact e
  have rowR : ∀ a : Fin j, ∑ c, S.hT (F'.fvec (Fin.castLE hj a)) (F.fvec (Fin.castLE hj c)) * w (Sum.inl c) +
      ∑ c, S.hT (F'.fvec (Fin.castLE hj a)) (F'.fvec (Fin.castLE hj c)) * w (Sum.inr c) = 0 := by
    intro a
    have e := congrFun hw (Sum.inr a)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at e
    exact e
  have hZ : ∀ a c : Fin j, S.hT (F'.fvec (Fin.castLE hj a)) (F.fvec (Fin.castLE hj c)) =
      ((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj))ᴴ a c := by
    intro a c
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Zhat, brS]
    exact (S.herm.eq _ _).symm
  have hmvL : ∀ a : Fin j, (((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj)) *ᵥ
      (fun c => w (Sum.inr c))) a =
      ∑ c, S.hT (F.fvec (Fin.castLE hj a)) (F'.fvec (Fin.castLE hj c)) * w (Sum.inr c) := fun a => rfl
  have hmvR : ∀ a : Fin j, (((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj))ᴴ *ᵥ
      (fun c => w (Sum.inl c))) a =
      ∑ c, S.hT (F'.fvec (Fin.castLE hj a)) (F.fvec (Fin.castLE hj c)) * w (Sum.inl c) := by
    intro a
    simp only [Matrix.mulVec, dotProduct, hZ]
  have hw_of : (fun c => w (Sum.inl c)) = 0 → (fun c => w (Sum.inr c)) = 0 → w = 0 := by
    intro h1 h2
    funext k
    rcases k with c | c
    · exact congrFun h1 c
    · exact congrFun h2 c
  rcases hcase with ⟨hjr, hD⟩ | ⟨hjr, hG⟩
  · have hdet := geo_Z_det F F' hj hD
    have hFX : ∀ a : Fin j, F.fvec (Fin.castLE hj a) ∈ F.X := by
      intro a
      have ha : a.val < r := by have := a.isLt; omega
      rw [geo_castLE_eq hj a ha, geo_fvec_cast]
      exact Submodule.subset_span ⟨_, rfl⟩
    have hF'X : ∀ a : Fin j, F'.fvec (Fin.castLE hj a) ∈ F'.X := by
      intro a
      have ha : a.val < r := by have := a.isLt; omega
      rw [geo_castLE_eq hj a ha, geo_fvec_cast]
      exact Submodule.subset_span ⟨_, rfl⟩
    apply hw_of
    · have hdetH : (((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj))ᴴ).det ≠ 0 := by
        rw [Matrix.det_conjTranspose]
        exact fun h0 => hdet (star_eq_zero.1 h0)
      refine Matrix.eq_zero_of_mulVec_eq_zero hdetH ?_
      funext a
      rw [hmvR a, Pi.zero_apply]
      have hz : ∀ c : Fin j, S.hT (F'.fvec (Fin.castLE hj a)) (F'.fvec (Fin.castLE hj c)) = 0 :=
        fun c => geo_X_X F' _ _ (hF'X a) (hF'X c)
      have e := rowR a
      simp only [hz, zero_mul, Finset.sum_const_zero, add_zero] at e
      exact e
    · refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
      funext a
      rw [hmvL a, Pi.zero_apply]
      have hz : ∀ c : Fin j, S.hT (F.fvec (Fin.castLE hj a)) (F.fvec (Fin.castLE hj c)) = 0 :=
        fun c => geo_X_X F _ _ (hFX a) (hFX c)
      have e := rowL a
      simp only [hz, zero_mul, Finset.sum_const_zero, zero_add] at e
      exact e
  · subst hjr
    have hcl : ∀ c : Fin (r + 1), Fin.castLE hj c = c := fun c => Fin.ext rfl
    have hPL : ∀ a : Fin (r + 1), ∑ c, S.hT (F.fvec (Fin.castLE hj a)) (F.fvec (Fin.castLE hj c)) *
        w (Sum.inl c) = if a = Fin.last r then -T * w (Sum.inl (Fin.last r)) else 0 := by
      intro a
      simp only [hcl]
      rw [Fin.sum_univ_castSucc]
      rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
      · rw [if_neg (Fin.castSucc_lt_last b).ne]
        have he : ∀ c : Fin r, S.hT (F.fvec b.castSucc) (F.fvec c.castSucc) = 0 := fun c => by
          rw [geo_fvec_cast, geo_fvec_cast]
          exact F.e_iso b c
        simp only [he, zero_mul, Finset.sum_const_zero, zero_add]
        rw [geo_fvec_cast, geo_fvec_last, F.z_orth b, zero_mul]
      · rw [if_pos rfl]
        have hz0 : ∀ c : Fin r, S.hT (F.fvec (Fin.last r)) (F.fvec c.castSucc) = 0 := fun c => by
          rw [geo_fvec_last, geo_fvec_cast, ← S.herm.eq (F.e c) F.z, F.z_orth c, map_zero]
        simp only [hz0, zero_mul, Finset.sum_const_zero, zero_add]
        rw [geo_fvec_last, F.z_norm]
    have hUR : ∀ a : Fin (r + 1), ∑ c, S.hT (F'.fvec (Fin.castLE hj a)) (F'.fvec (Fin.castLE hj c)) *
        w (Sum.inr c) = if a = Fin.last r then -T' * w (Sum.inr (Fin.last r)) else 0 := by
      intro a
      simp only [hcl]
      rw [Fin.sum_univ_castSucc]
      rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
      · rw [if_neg (Fin.castSucc_lt_last b).ne]
        have he : ∀ c : Fin r, S.hT (F'.fvec b.castSucc) (F'.fvec c.castSucc) = 0 := fun c => by
          rw [geo_fvec_cast, geo_fvec_cast]
          exact F'.e_iso b c
        simp only [he, zero_mul, Finset.sum_const_zero, zero_add]
        rw [geo_fvec_cast, geo_fvec_last, F'.z_orth b, zero_mul]
      · rw [if_pos rfl]
        have hz0 : ∀ c : Fin r, S.hT (F'.fvec (Fin.last r)) (F'.fvec c.castSucc) = 0 := fun c => by
          rw [geo_fvec_last, geo_fvec_cast, ← S.herm.eq (F'.e c) F'.z, F'.z_orth c, map_zero]
        simp only [hz0, zero_mul, Finset.sum_const_zero, zero_add]
        rw [geo_fvec_last, F'.z_norm]
    have hZy : ((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj)) *ᵥ (fun c => w (Sum.inr c)) =
        Pi.single (Fin.last r) (T * w (Sum.inl (Fin.last r))) := by
      funext a
      have e := rowL a
      rw [hPL a] at e
      rw [hmvL a]
      rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
      · rw [if_neg (Fin.castSucc_lt_last b).ne, zero_add] at e
        rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last b).ne]
        exact e
      · rw [if_pos rfl] at e
        rw [Pi.single_eq_same]
        linear_combination e
    have hZx : ((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj))ᴴ *ᵥ (fun c => w (Sum.inl c)) =
        Pi.single (Fin.last r) (T' * w (Sum.inr (Fin.last r))) := by
      funext a
      have e := rowR a
      rw [hUR a] at e
      rw [hmvR a]
      rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
      · rw [if_neg (Fin.castSucc_lt_last b).ne, add_zero] at e
        rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last b).ne]
        exact e
      · rw [if_pos rfl] at e
        rw [Pi.single_eq_same]
        linear_combination e
    have hadj : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (v : Fin (r + 1) → E) (s : E),
        M *ᵥ v = Pi.single (Fin.last r) s → M.det * v (Fin.last r) = M.adjugate (Fin.last r) (Fin.last r) * s := by
      intro M v s hv
      have h1 : M.adjugate *ᵥ (M *ᵥ v) = M.det • v := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul]
        funext i
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      rw [hv] at h1
      have h2 := congrFun h1 (Fin.last r)
      simp only [Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul] at h2
      exact h2.symm
    have hdl : Dl F F' r = (((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj)).submatrix
        Fin.castSucc Fin.castSucc).det := by
      unfold Dl leadMinorE
      exact dif_pos (Nat.le_succ r)
    have hDl : Dl F F' (r + 1) = ((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj)).det := by
      unfold Dl leadMinorE
      exact dif_pos hj
    have hadjll : ((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj)).adjugate (Fin.last r) (Fin.last r) =
        Dl F F' r := by
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, hdl, Fin.val_last,
        (Even.neg_one_pow ⟨r, rfl⟩ : ((-1 : E) ^ (r + r)) = 1), one_mul]
    have E1 := hadj _ _ _ hZy
    have E2 := hadj _ _ _ hZx
    rw [hadjll, ← hDl] at E1
    rw [Matrix.det_conjTranspose, ← Matrix.adjugate_conjTranspose, Matrix.conjTranspose_apply, hadjll, ← hDl] at E2
    unfold Gflag at hG
    have hx0 : w (Sum.inl (Fin.last r)) = 0 := by
      have h0 : w (Sum.inl (Fin.last r)) * (Dl F F' (r + 1) * star (Dl F F' (r + 1)) -
          T * T' * (Dl F F' r * star (Dl F F' r))) = 0 := by
        linear_combination Dl F F' (r + 1) * E2 + star (Dl F F' r) * T' * E1
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hG
    have hy0 : w (Sum.inr (Fin.last r)) = 0 := by
      have h0 : w (Sum.inr (Fin.last r)) * (Dl F F' (r + 1) * star (Dl F F' (r + 1)) -
          T * T' * (Dl F F' r * star (Dl F F' r))) = 0 := by
        linear_combination star (Dl F F' (r + 1)) * E1 + Dl F F' r * T * E2
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hG
    have hZy0 : ((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj)) *ᵥ (fun c => w (Sum.inr c)) = 0 := by
      rw [hZy, hx0, mul_zero, Pi.single_zero]
    have hZx0 : ((Zhat F F').submatrix (Fin.castLE hj) (Fin.castLE hj))ᴴ *ᵥ (fun c => w (Sum.inl c)) = 0 := by
      rw [hZx, hy0, mul_zero, Pi.single_zero]
    have lead : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (v : Fin (r + 1) → E),
        M *ᵥ v = 0 → v (Fin.last r) = 0 → (M.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 → v = 0 := by
      intro M v hMv hvl hdet
      have hv' : (fun c : Fin r => v c.castSucc) = 0 := by
        refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
        funext a
        have e := congrFun hMv a.castSucc
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hvl, mul_zero, add_zero,
          Pi.zero_apply] at e
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply]
        exact e
      funext c
      rcases Fin.eq_castSucc_or_eq_last c with ⟨b, rfl⟩ | rfl
      · exact congrFun hv' b
      · exact hvl
    have full : ∀ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (v : Fin (r + 1) → E),
        M *ᵥ v = 0 → v (Fin.last r) = 0 → (M.det ≠ 0 ∨ (M.submatrix Fin.castSucc Fin.castSucc).det ≠ 0) →
        v = 0 := by
      intro M v hMv hvl h
      rcases h with h | h
      · exact Matrix.eq_zero_of_mulVec_eq_zero h hMv
      · exact lead M v hMv hvl h
    have hor : Dl F F' (r + 1) ≠ 0 ∨ Dl F F' r ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hG
      rw [hc.1, hc.2]
      ring
    apply hw_of
    · apply full _ _ hZx0 hx0
      rcases hor with h | h
      · left
        rw [Matrix.det_conjTranspose, ← hDl]
        exact fun h0 => h (star_eq_zero.1 h0)
      · right
        rw [← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose, ← hdl]
        exact fun h0 => h (star_eq_zero.1 h0)
    · apply full _ _ hZy0 hy0
      rcases hor with h | h
      · left
        rw [← hDl]
        exact h
      · right
        rw [← hdl]
        exact h
end Formalism.MainNotions.BridgeLemma

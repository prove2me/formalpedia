-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.geometric_decomposition_maps_perp_into_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:31:57.886012+00:00
-- url     : https://prove2.me/submissions/41abab38-876b-4060-90de-c897626feeea

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Theorems.hex_7b.hex_41.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_cast
import Theorems.hex_41.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_geo_Xa_mono
import Theorems.hex_41.hex_8d.Thm_Formalism_MainNotions_BridgeLemma_geo_Xa_le_X
import Theorems.hex_2b.hex_1e.Thm_Formalism_MainNotions_BridgeLemma_geo_X_X
import Theorems.hex_52.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_geo_castLE_eq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_46.hex_0e.Thm_Formalism_MainNotions_BridgeLemma_geo_img_mem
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
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') (hj : j ≤ r + 1) (A A' : Matrix (Fin j) (Fin j) E)
    (hA : StrictUp A) (hA' : StrictUp A') (Y : S.V →ₗ[E] S.V) (hdec : GeoDec F F' hj A A' Y) (H1 : Y ∈ LieU S)
    (H2 : ∀ a : Fin j, Y (F.fvec (Fin.castLE hj a)) = geoImg F hj A a)
    (hcase : (j ≤ r ∧ (Matrix.of fun a c : Fin j =>
        S.hT (F.fvec (Fin.castLE hj a)) (F'.fvec (Fin.castLE hj c))).det ≠ 0) ∨
      (j = r + 1 ∧ ∀ y : S.V, (∀ a, S.hT (F.fvec a) y = 0) → S.hT y y = 0 → y ∈ F.X)) :
    ∀ x ∈ perpS S F.X, Y x ∈ F.X ∧ (j ≤ r → Y x ∈ F.Xa (j - 1)) := by
  intro x hx
  have hx' : ∀ u ∈ F.X, S.hT u x = 0 := hx
  have H1' : ∀ x y, S.hT (Y x) y + S.hT x (Y y) = 0 := H1
  obtain ⟨α, β, hYx, h2, -⟩ := hdec x
  have hP : ∑ a, α a • geoImg F hj A a ∈ F.X :=
    sum_mem fun a _ => Submodule.smul_mem _ _ (geo_Xa_le_X F _ (geo_img_mem F hj A hA a))
  rcases hcase with ⟨hjr, hdet⟩ | ⟨hjr, han⟩
  · have hFX : ∀ a : Fin j, F.fvec (Fin.castLE hj a) ∈ F.X := by
      intro a
      have ha : a.val < r := by have := a.isLt; omega
      rw [geo_castLE_eq hj a ha, geo_fvec_cast]
      exact Submodule.subset_span ⟨_, rfl⟩
    have hβ : β = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero hdet ?_
      funext a
      have e := h2 a
      have hz : ∀ c, S.hT (F.fvec (Fin.castLE hj a)) (F.fvec (Fin.castLE hj c)) = 0 :=
        fun c => geo_X_X F _ _ (hFX a) (hFX c)
      rw [hx' _ (hFX a)] at e
      simp only [hz, zero_mul, Finset.sum_const_zero, zero_add] at e
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      exact e.symm
    subst hβ
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at hYx
    have hmem : Y x ∈ F.Xa (j - 1) := by
      rw [hYx]
      refine sum_mem fun a _ => Submodule.smul_mem _ _ ?_
      have ha : a.val ≤ j - 1 := by have := a.isLt; omega
      exact geo_Xa_mono F ha (geo_img_mem F hj A hA a)
    exact ⟨geo_Xa_le_X F _ hmem, fun _ => hmem⟩
  · refine ⟨?_, fun h => absurd h (by omega)⟩
    have hQ : ∑ a, β a • geoImg F' hj A' a ∈ F'.X :=
      sum_mem fun a _ => Submodule.smul_mem _ _ (geo_Xa_le_X F' _ (geo_img_mem F' hj A' hA' a))
    have hYimg : ∀ a : Fin j, Y (geoImg F hj A a) ∈ F.X := by
      intro a
      simp only [geoImg, map_sum, map_smul, H2]
      exact sum_mem fun b _ => Submodule.smul_mem _ _ (geo_Xa_le_X F _ (geo_img_mem F hj A hA b))
    have hs1 : S.hT (Y x) (∑ a, α a • geoImg F hj A a) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_smul]
      have h1 := H1' x (geoImg F hj A a)
      have h0 : S.hT x (Y (geoImg F hj A a)) = 0 := by
        rw [← S.herm.eq (Y (geoImg F hj A a)) x, hx' _ (hYimg a), map_zero]
      rw [h0, add_zero] at h1
      rw [h1, smul_zero]
    set P := ∑ a, α a • geoImg F hj A a with hPdef
    set Q := ∑ a, β a • geoImg F' hj A' a with hQdef
    apply han
    · intro p
      have hp : p.val < j := by have := p.isLt; omega
      have hpe : F.fvec p = F.fvec (Fin.castLE hj ⟨p.val, hp⟩) := rfl
      have h1 := H1' (F.fvec p) x
      rw [hpe, H2, hx' _ (geo_Xa_le_X F _ (geo_img_mem F hj A hA _)), zero_add] at h1
      rw [hpe]
      exact h1
    · have hPP : S.hT P P = 0 := geo_X_X F _ _ hP hP
      have hQQ : S.hT Q Q = 0 := geo_X_X F' _ _ hQ hQ
      have hQP : S.hT Q P = 0 := by
        have h5 := hs1
        rw [hYx, map_add, LinearMap.add_apply, hPP, zero_add] at h5
        exact h5
      have hPQ : S.hT P Q = 0 := by
        rw [← S.herm.eq Q P, hQP, map_zero]
      rw [hYx]
      simp only [map_add, LinearMap.add_apply, hPP, hQQ, hPQ, hQP, add_zero]
end Formalism.MainNotions.BridgeLemma

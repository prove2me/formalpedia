-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.geo_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:12:24.167677+00:00
-- url     : https://prove2.me/submissions/22bdebf9-087c-44e4-a3bd-6ecf0b589e85

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Theorems.hex_7b.hex_41.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_cast
import Theorems.hex_41.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_geo_Xa_mono
import Theorems.hex_3a.hex_e4.Thm_Formalism_MainNotions_BridgeLemma_geo_fvec_perp
import Theorems.hex_af.hex_6a.Thm_Formalism_MainNotions_BridgeLemma_geo_coefX
import Theorems.hex_52.hex_d2.Thm_Formalism_MainNotions_BridgeLemma_geo_castLE_eq
import Theorems.hex_44.hex_13.Thm_Formalism_MainNotions_BridgeLemma_geo_W_mem
import Theorems.hex_a2.hex_ca.Thm_Formalism_MainNotions_BridgeLemma_geo_W_split
import Theorems.hex_5b.hex_03.Thm_Formalism_MainNotions_BridgeLemma_geo_sum_range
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {j : ℕ} (hj : j ≤ r + 1)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (F : FlagG S r T) (A : Matrix (Fin j) (Fin j) E) (hA : StrictUp A) (Y : S.V →ₗ[E] S.V)
    (H1 : Y ∈ LieU S)
    (H2 : ∀ a : Fin j, Y (F.fvec (Fin.castLE hj a)) = ∑ b, A b a • F.fvec (Fin.castLE hj b))
    (H3 : ∀ x ∈ perpS S F.X, Y x ∈ F.X ∧ (j ≤ r → Y x ∈ F.Xa (j - 1))) :
    Y ∈ F.LieN ∧ F.ell Y = supSum A := by
  constructor
  · show Y ∈ LieU S ∧ (∀ a : ℕ, 1 ≤ a → a ≤ r → ∀ x ∈ F.Xa a, Y x ∈ F.Xa (a - 1)) ∧
      ∀ x ∈ perpS S F.X, Y x ∈ F.X
    refine ⟨H1, ?_, fun x hx => (H3 x hx).1⟩
    intro a ha1 har x hx
    have hsub : F.Xa a ≤ (F.Xa (a - 1)).comap Y := by
      show Submodule.span E (F.e '' {i | i.1 < a}) ≤ _
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi' : i.val < a := hi
      show Y (F.e i) ∈ F.Xa (a - 1)
      by_cases hij : i.val < j
      · have he : F.e i = F.fvec (Fin.castLE hj ⟨i.val, hij⟩) := by
          rw [geo_castLE_eq hj ⟨i.val, hij⟩ i.isLt, geo_fvec_cast]
        have hle : i.val ≤ a - 1 := by omega
        rw [he, H2]
        exact geo_Xa_mono F hle (geo_W_mem hj F A hA ⟨i.val, hij⟩)
      · have hperp : F.e i ∈ perpS S F.X := by
          rw [← geo_fvec_cast F i]
          exact geo_fvec_perp F _
        have hjr : j ≤ r := by have := i.isLt; omega
        have hle : j - 1 ≤ a - 1 := by omega
        exact geo_Xa_mono F hle ((H3 _ hperp).2 hjr)
    exact hsub hx
  · let G : ℕ → E := fun n => if h : n + 1 < j then A ⟨n, by omega⟩ ⟨n + 1, h⟩ else 0
    have hg : ∀ i : Fin r, F.coefX (Y (F.fvec i.succ)) i = G i.val := by
      intro i
      by_cases h : i.val + 1 < j
      · simp only [G, dif_pos h]
        obtain ⟨y, hy, hyeq⟩ := geo_W_split hj F A hA ⟨i.val + 1, h⟩ i rfl
        have hsucc : F.fvec i.succ = F.fvec (Fin.castLE hj ⟨i.val + 1, h⟩) := rfl
        rw [hsucc, H2, hyeq]
        exact geo_coefX F i _ y hy
      · simp only [G, dif_neg h]
        have hjr : j ≤ r := by have := i.isLt; omega
        have hle : j - 1 ≤ i.val := by omega
        have hmem : Y (F.fvec i.succ) ∈ F.Xa i.val :=
          geo_Xa_mono F hle ((H3 _ (geo_fvec_perp F _)).2 hjr)
        have := geo_coefX F i 0 _ hmem
        rwa [zero_smul, zero_add] at this
    have e1 : F.ell Y = ∑ n ∈ Finset.range r, G n := by
      unfold FlagG.ell
      rw [← Fin.sum_univ_eq_sum_range G r]
      exact Finset.sum_congr rfl fun i _ => hg i
    have e2 : supSum A = ∑ n ∈ Finset.range j, G n := by
      rw [← Fin.sum_univ_eq_sum_range G j]
      rfl
    rw [e1, e2]
    exact geo_sum_range hj G fun n hn => by
      simp only [G]
      rw [dif_neg (show ¬ (n + 1 < j) by omega)]
end Formalism.MainNotions.BridgeLemma

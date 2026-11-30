-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.dpar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:33:04.29928+00:00
-- url     : https://prove2.me/submissions/8dabdb3d-3ab4-4d5d-81ac-d9a1e320e29c

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_8c.hex_eb.Thm_GlobalTheory_SignedHC_GridData_mem_cloud
import Theorems.hex_62.hex_69.Thm_GlobalTheory_SignedHC_GridData_mem_parD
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
open GlobalTheory.SignedHC.GridData
variable (G : GridData)
variable {G}
variable (G)
variable {G}
variable (G)
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution {D : D7} (P : TPar D) (τ : D.what₂.Tau) (hk : G.k = D.R.k) (hm : G.m = D.R.m) (ht : G.t = P.t)
    (hv : ∀ i, P.v τ i = G.v (i.1 + 2)) (hb : ∀ l, P.b τ l = G.b (l.1 + 1)) (he : ∀ l, P.e τ l = G.e (l.1 + 1))
    {j : ℕ} (hj : j ≤ G.m) : P.Dpar j τ = shift (if Odd j then P.eta τ else 0) (G.parD 0 j) := by
  unfold TPar.Dpar shift
  congr 1
  ext x
  rw [mem_parD]
  simp only [mem_union, mem_image, mem_biUnion, mem_filter, mem_univ, true_and, hv, hb, he, mem_cloud, blockM, ht,
    or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · constructor
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.1 + 2, by omega, by have := i.2; omega, rfl⟩, rfl⟩
    · rintro ⟨⟨i, h1, h2, h3⟩, h4⟩
      exact ⟨⟨i - 2, by omega⟩, Prod.ext (by rw [h3]; simp only [Nat.sub_add_cancel h1]) h4.symm⟩
  · have hs : ∀ l : ℕ, decide (l ≤ j ∨ Even (l - j)) = decide (l + 1 ≤ j + 1 ∨ Even (l + 1 - j - 1)) := fun l => by
      rw [show l + 1 - j - 1 = l - j by omega]; simp
    constructor
    · rintro ⟨l, rfl⟩; exact ⟨l.1 + 1, by omega, by have := l.2; omega, by rw [hs]⟩
    · rintro ⟨l, h1, h2, rfl⟩
      exact ⟨⟨l - 1, by omega⟩, by rw [hs]; simp only [Nat.sub_add_cancel h1]⟩
  · constructor
    · rintro ⟨l, hl, y, hy, rfl⟩; exact Or.inl ⟨l.1 + 1, by omega, by omega, hy, rfl⟩
    · rintro (⟨l, h1, h2, h3, h4⟩ | ⟨l, h1, h2, -⟩)
      · exact ⟨⟨l - 1, by omega⟩, by simp only; omega, x.1, by simpa only [Nat.sub_add_cancel h1] using h3,
          Prod.ext rfl h4.symm⟩
      · omega
end GlobalTheory.SignedHC.GridData

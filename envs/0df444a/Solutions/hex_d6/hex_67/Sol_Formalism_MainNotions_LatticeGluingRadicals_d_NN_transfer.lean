-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_NN_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:00:38.052708+00:00
-- url     : https://prove2.me/submissions/ea06b11b-f163-463e-a5a4-076dcbceb9a1

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_32.hex_76.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_X_le
import Theorems.hex_7a.hex_45.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_map_X
import Theorems.hex_08.hex_4d.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_mem_lp
import Theorems.hex_f3.hex_f1.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_mul_notMem
import Theorems.hex_72.hex_48.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_orth_anti
import Theorems.hex_65.hex_31.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_z_orthX
import Theorems.hex_66.hex_40.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_X_orthX
import Theorems.hex_1d.hex_8c.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_beta_osmul
import Theorems.hex_64.hex_3a.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_beta_Lam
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {F : LFlag S r T} {F' F'' : LFlag S r T'} {Λ : Submodule (𝓞 E) S.V}
  {β : S.V ≃ₗ[E] S.V} {g : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hp : IsPair Λ F F' F'' β g) (hU' : HU Λ F F')
    (hA3 : Hp Λ F F' = Th Λ F F' F'' β) (P : HeightOneSpectrum (𝓞 E)) {ta ta' : E} {y y' : S.V}
    (hy : y ∈ orth S (Xplus F)) (hy' : y' ∈ orth S (Xplus F'))
    (hN : d_NN Λ g F F' P ta ta' y y') : d_NN Λ g F F'' P ta ta' y (β y') := by
  obtain ⟨θ, hθ, l, hl, l', hl', h1, h2, h3⟩ := hN
  have hθX : θ ∈ orth S (Xsp F) := d_orth_anti (a_X_le hU').1 hθ
  have hθX' : θ ∈ orth S (Xsp F') := d_orth_anti (a_X_le hU').2 hθ
  have hlX : l ∈ orth S (Xsp F) := by
    have e : l = θ + y + ta • F.fl.z - (θ + y + ta • F.fl.z - l) := by abel
    rw [e]
    exact sub_mem (add_mem (add_mem hθX (d_orth_anti le_sup_left hy))
      (Submodule.smul_mem _ _ (d_z_orthX F))) (d_X_orthX F h1)
  have hlX' : l' ∈ orth S (Xsp F') := by
    have e : l' = θ + y' + ta' • F'.fl.z - (θ + y' + ta' • F'.fl.z - l') := by abel
    rw [e]
    exact sub_mem (add_mem (add_mem hθX' (d_orth_anti le_sup_left hy'))
      (Submodule.smul_mem _ _ (d_z_orthX F'))) (d_X_orthX F' h2)
  rw [hA3] at hθ
  obtain ⟨pr, hpr, rfl⟩ := hθ
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hpr
  obtain ⟨s₁, hs₁, hl⟩ := d_mem_lp.1 hl
  obtain ⟨s₂, hs₂, hl'⟩ := d_mem_lp.1 hl'
  obtain ⟨s₃, hs₃, h3⟩ := d_mem_lp.1 h3
  refine ⟨pr.2, hp1.2, l, d_mem_lp.2 ⟨s₁, hs₁, hl⟩, β l',
    d_mem_lp.2 ⟨s₂, hs₂, by rw [← d_beta_osmul]; exact d_beta_Lam hp hl'⟩, ?_, ?_, ?_⟩
  · have e : pr.2 + y + ta • F.fl.z - l =
        (LinearMap.fst E S.V S.V pr + y + ta • F.fl.z - l) - (pr.1 - pr.2) := by
      simp only [LinearMap.fst_apply]
      abel
    rw [e]
    exact sub_mem h1 hp2
  · have hb : β (LinearMap.fst E S.V S.V pr + y' + ta' • F'.fl.z - l') ∈ Xsp F'' := by
      rw [← d_map_X hp]
      exact ⟨_, h2, rfl⟩
    have e : pr.2 + β y' + ta' • F''.fl.z - β l' =
        β (LinearMap.fst E S.V S.V pr + y' + ta' • F'.fl.z - l') - (β pr.1 - pr.2) := by
      simp only [LinearMap.fst_apply, map_sub, map_add, map_smul, hp.2.2.1]
      abel
    rw [e]
    exact sub_mem hb hp3
  · refine d_mem_lp.2 ⟨s₁ * s₂ * s₃, d_mul_notMem (d_mul_notMem hs₁ hs₂) hs₃, ?_⟩
    have a1 : (s₁ * s₂ * s₃) • l ∈ Lrep Λ F := by
      refine ⟨?_, Submodule.smul_mem _ _ hlX⟩
      have : (s₁ * s₂ * s₃) • l = (s₂ * s₃) • (s₁ • l) := by rw [smul_smul]; congr 1; ring
      rw [this]
      exact Submodule.smul_mem _ _ hl
    have a2 : (s₁ * s₂ * s₃) • l' ∈ Lrep Λ F' := by
      refine ⟨?_, Submodule.smul_mem _ _ hlX'⟩
      have : (s₁ * s₂ * s₃) • l' = (s₁ * s₃) • (s₂ • l') := by rw [smul_smul]; congr 1; ring
      rw [this]
      exact Submodule.smul_mem _ _ hl'
    have a3 : (s₁ * s₂ * s₃) • l - (s₁ * s₂ * s₃) • l' ∈ NgX Λ g F F' := by
      have : (s₁ * s₂ * s₃) • l - (s₁ * s₂ * s₃) • l' = (s₁ * s₂) • (s₃ • (l - l')) := by
        rw [smul_smul, smul_sub]
      rw [this]
      exact Submodule.smul_mem _ _ h3
    have := (hp.2.2.2 _ a2 _ a1).1 a3
    rwa [d_beta_osmul, ← smul_sub] at this
end Formalism.MainNotions.LatticeGluingRadicals

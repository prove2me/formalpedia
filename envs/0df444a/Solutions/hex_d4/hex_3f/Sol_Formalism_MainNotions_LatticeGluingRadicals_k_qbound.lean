-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.k_qbound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:17:51.519299+00:00
-- url     : https://prove2.me/submissions/df59e86d-49ae-42ae-a94a-aad86a11e442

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
import Theorems.hex_a5.hex_98.Thm_Formalism_MainNotions_LatticeGluingRadicals_radical_positive_each_embedding
import Theorems.hex_98.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_HNd
import Theorems.hex_e6.hex_66.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_orth
import Theorems.hex_2f.hex_d3.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_La_Hp
import Theorems.hex_d6.hex_34.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Th_le_Hp
import Theorems.hex_b0.hex_6a.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_int_of_unimod
import Theorems.hex_39.hex_d0.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_gO
import Theorems.hex_e2.hex_b9.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_radL
import Theorems.hex_78.hex_ce.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_radR
import Theorems.hex_f8.hex_21.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Th_le_radL
import Theorems.hex_31.hex_f7.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_Hp_aniso
import Theorems.hex_9d.hex_84.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_split
import Theorems.hex_28.hex_e3.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_bLin_apply
import Theorems.hex_4c.hex_be.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_main_form
import Theorems.hex_17.hex_1a.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_b_bound_H
import Theorems.hex_c9.hex_25.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_ln_le_Sp
import Theorems.hex_8e.hex_3c.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_Th_swap
import Theorems.hex_12.hex_da.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_radL_swap
import Theorems.hex_ec.hex_26.Thm_Formalism_MainNotions_LatticeGluingRadicals_k_Q_lat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4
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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {g : ℕ}
variable {F : LFlag S r (T : E)} {F' F'' : LFlag S r (T' : E)} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hc : StarConj E) (hΛ : Submodule.IsLattice E Λ) (hUni : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (hg : 0 < g) (hz : IsLift Λ F) (hz' : IsLift Λ F') (hz'' : IsLift Λ F'') (hG' : Gval F F' ≠ 0)
    (hG'' : Gval F F'' ≠ 0) (hP : IsPair Λ F F' F'' β g) (hPos : PosX F) (hPos'' : PosX F'') (k : ℕ)
    (h1 : finrank E (Hp Λ F F') = k - 1) (h2 : finrank E (Hp Λ F F'') = k - 1)
    (r1 : finrank E (radL Λ F F' F'' β) = finrank E (Th Λ F F' F'' β) + 1)
    (r2 : finrank E (radR Λ F F' F'' β) = finrank E (Th Λ F F' F'' β) + 1) :
    (g : ℝ) ^ ((s0 Λ F F' F'' β k - 2) * finrank ℚ E) ≤
      2 ^ ((s0 Λ F F' F'' β k - 2) * finrank ℚ E) * latDet S (k_Q Λ g F F' F'' β) *
        latDet S (k_Q Λ g F F'' F' β.symm) := by
  have hU' : HU Λ F F' := a_HU Λ hΛ F F' hz.2 hz'.2
  have hU'' : HU Λ F F'' := a_HU Λ hΛ F F'' hz.2 hz''.2
  have hN' : HNd F F' := a_HNd F F' hG'
  have hN'' : HNd F F'' := a_HNd F F'' hG''
  have an' := h_Hp_aniso hU' hN' hPos
  have an'' := h_Hp_aniso hU'' hN'' hPos
  obtain ⟨f1, s1, d1⟩ := k_Q_lat (F'' := F'') (β := β) hΛ hg hz hz' hz'' hG' hPos
  obtain ⟨f2, s2, d2⟩ := k_Q_lat (F' := F'') (F'' := F') (β := β.symm) hΛ hg hz hz'' hz' hG'' hPos
  have hRs := k_radL_swap hP
  have hTs := k_Th_swap hP
  rw [hRs] at d2
  have e1 : finrank E ↥(k_Sp Λ F F' F'' β ⊓ orth S (k_ln Λ F F' F'' β)) = s0 Λ F F' F'' β k - 2 := by
    unfold s0; omega
  have e2 : finrank E ↥(k_Sp Λ F F'' F' β.symm ⊓ orth S (k_ln Λ F F'' F' β.symm)) =
      s0 Λ F F' F'' β k - 2 := by
    unfold s0; omega
  have radL0 : ∀ x ∈ radL Λ F F' F'' β, ∀ y ∈ Hp Λ F F'', j_bLin S β x y = 0 :=
    fun x hx y hy => (c_mem_radL.1 hx).2 y hy
  have inversePRadius : ∀ y ∈ radL Λ F F'' F' β.symm, ∀ x ∈ Hp Λ F F', j_bLin S β x y = 0 := by
    intro y hy x hx
    rw [hRs] at hy
    exact (c_mem_radR.1 hy).2 x hx
  have hTh_sw : Th Λ F F'' F' β.symm ≤ radL Λ F F'' F' β.symm := c_Th_le_radL hU'
  refine j_main_form hc e1 e2
    (fun τ x hx hx0 => radical_positive_each_embedding Λ hU' hN' hPos τ x hx.1.1 hx0)
    (fun τ x hx hx0 => radical_positive_each_embedding Λ hU'' hN'' hPos τ x hx.1.1 hx0)
    f1 f2 s1 s2 (j_bLin S β) ?_ g hg ?_ ?_
  ·
    intro y hy hall
    have hyH : y ∈ Hp Λ F F'' := hy.1.1
    have hrad : y ∈ radR Λ F F' F'' β := by
      refine c_mem_radR.2 ⟨hyH, fun X hX => ?_⟩
      rw [← (j_split (c_Th_le_Hp (Λ := Λ) (F := F) (F' := F') (F'' := F'') (β := β)) an').1] at hX
      obtain ⟨θ, hθ, q, hq, rfl⟩ := Submodule.mem_sup.1 hX
      have hq' : q ∈ k_Sp Λ F F' F'' β := hq
      rw [← (j_split (k_ln_le_Sp (Λ := Λ) (F := F) (F' := F') (F'' := F'') (β := β))
        (fun x hx => an' x hx.1)).1] at hq'
      obtain ⟨ρ, hρ, q₁, hq₁, rfl⟩ := Submodule.mem_sup.1 hq'
      have v1 := radL0 θ (c_Th_le_radL hU'' hθ) y hyH
      have v2 := radL0 ρ hρ.1 y hyH
      have v3 := hall q₁ hq₁
      rw [← j_bLin_apply, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, v1, v2, v3]
      simp
    rw [← hRs] at hrad
    have hln : y ∈ k_ln Λ F F'' F' β.symm := ⟨hrad, hy.1.2⟩
    exact an'' y hyH (c_mem_orth.1 hy.2 y hln)
  ·
    intro x hx y hy
    obtain ⟨ψ, hψ, ρ, hρ, ex⟩ := Submodule.mem_sup.1 hx.1
    obtain ⟨x', hx', θ, hθ, eψ⟩ := Submodule.mem_sup.1 hψ.1
    obtain ⟨ψ'', hψ'', ρ'', hρ'', ey⟩ := Submodule.mem_sup.1 hy.1
    obtain ⟨x'', hx'', θ'', hθ'', eψ''⟩ := Submodule.mem_sup.1 hψ''.1
    obtain ⟨o, ho⟩ := c_b_gO hP (c_int_of_unimod hUni) x' hx' x'' hx''
    refine ⟨o, ?_⟩
    rw [← ho, ← j_bLin_apply]
    have hyH : y ∈ Hp Λ F F'' := hy.2.1.1
    have hx'H : x' ∈ Hp Λ F F' := c_La_Hp Λ g hx'
    have v1 := radL0 θ (c_Th_le_radL hU'' hθ) y hyH
    have v2 := radL0 ρ hρ.1 y hyH
    have v3 := inversePRadius θ'' (hTh_sw hθ'') x' hx'H
    have v4 := inversePRadius ρ'' hρ''.1 x' hx'H
    have t1 : j_bLin S β x y = j_bLin S β x' y := by
      rw [← ex, ← eψ, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, v1, v2]
      simp
    have t2 : j_bLin S β x' y = j_bLin S β x' x'' := by
      rw [← ey, ← eψ'', map_add, map_add, v3, v4]
      simp
    rw [t1, t2]
  ·
    intro τ x hx y hy
    exact j_b_bound_H hc hP hU' hU'' hPos hPos'' τ hx.1.1 hy.1.1
end Formalism.MainNotions.LatticeGluingRadicals

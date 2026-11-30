-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.j_detB_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:43:32.557543+00:00
-- url     : https://prove2.me/submissions/b03297f0-03f9-4d21-b8c7-614b3db7fa07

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
import Theorems.hex_f8.hex_db.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_La_orthX
import Theorems.hex_1c.hex_f5.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_La_orthX__a4a59adea137
import Theorems.hex_1f.hex_de.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthXplus
import Theorems.hex_26.hex_77.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthX
import Theorems.hex_65.hex_07.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthX__d345fb27d360
import Theorems.hex_d6.hex_34.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Th_le_Hp
import Theorems.hex_0a.hex_b9.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Th___le_Hp_30e5666f760f
import Theorems.hex_fa.hex_36.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_bForm_sub_left
import Theorems.hex_ee.hex_de.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_bForm_sub_right
import Theorems.hex_72.hex_5f.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_vanish_left
import Theorems.hex_52.hex_e3.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_vanish_right
import Theorems.hex_4a.hex_64.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_Th
import Theorems.hex_ab.hex_36.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_Th___48b78e38b5e1
import Theorems.hex_b0.hex_6a.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_int_of_unimod
import Theorems.hex_39.hex_d0.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_b_gO
import Theorems.hex_19.hex_46.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Thp_le_La
import Theorems.hex_16.hex_69.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Th___sup_X_694fc6f85313
import Theorems.hex_7d.hex_38.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_le_span
import Theorems.hex_f5.hex_e5.Thm_Formalism_MainNotions_LatticeGluingRadicals_g_span_La
import Theorems.hex_31.hex_32.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_latDet_Psi
import Theorems.hex_e6.hex_8f.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_La_fg
import Theorems.hex_31.hex_f7.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_Hp_aniso
import Theorems.hex_02.hex_2b.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_Hp_inf_X
import Theorems.hex_15.hex_a5.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_iota_range
import Theorems.hex_71.hex_a5.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_iota_inj
import Theorems.hex_6b.hex_04.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_norm_ne
import Theorems.hex_dc.hex_40.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_main_abs
import Theorems.hex_8a.hex_fe.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_exists_orth
import Theorems.hex_9d.hex_84.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_split
import Theorems.hex_b2.hex_08.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_finrank_Q
import Theorems.hex_fe.hex_dd.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_Pr_lat
import Theorems.hex_4d.hex_5c.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_nrm_iota
import Theorems.hex_2b.hex_ef.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_bForm_iota_left
import Theorems.hex_9b.hex_97.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_bForm_iota_right
import Theorems.hex_2b.hex_55.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_bForm_add_left
import Theorems.hex_17.hex_1a.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_b_bound_H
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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hS : StarConj E) (hΛ : Submodule.IsLattice E Λ) (hUni : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (hg : 0 < g) (hz : IsLift Λ F) (hz' : IsLift Λ F') (hz'' : IsLift Λ F'') (hG' : Gval F F' ≠ 0)
    (hG'' : Gval F F'' ≠ 0) (hP : IsPair Λ F F' F'' β g) (hPos : PosX F) (hPos'' : PosX F'')
    {W : Submodule E S.V} {k : ℕ} (hW : WHypG F W k) (h1 : finrank E (Hp Λ F F') = k - 1)
    (h2 : finrank E (Hp Λ F F'') = k - 1) (hnd : BNondeg Λ F F' F'' β) :
    (g : ℝ) ^ ((s0 Λ F F' F'' β k - 1) * finrank ℚ E) ≤
      2 ^ ((s0 Λ F F' F'' β k - 1) * finrank ℚ E) *
        latDet S (Psi Λ F F' F'' β W (La Λ g F F')) * latDet S (Psi Λ F F' F'' β W (La Λ g F F'')) := by
  have hU' : HU Λ F F' := a_HU Λ hΛ F F' hz.2 hz'.2
  have hU'' : HU Λ F F'' := a_HU Λ hΛ F F'' hz.2 hz''.2
  have hN' : HNd F F' := a_HNd F F' hG'
  have hN'' : HNd F F'' := a_HNd F F'' hG''
  have s' := (g_span_La Λ F F' g hΛ (c_Thp_le_La hU')).1
  have s'' := (g_span_La Λ F F'' g hΛ (c_Thp_le_La hU'')).1
  have hL' : La Λ g F F' ≤ toO S (Hp Λ F F') := s' ▸ g_le_span _
  have hL'' : La Λ g F F'' ≤ toO S (Hp Λ F F'') := s'' ▸ g_le_span _
  have an' := h_Hp_aniso hU' hN' hPos
  have an'' := h_Hp_aniso hU'' hN'' hPos
  have D' := h_latDet_Psi (Λ := Λ) (F' := F') (F'' := F'') (β := β) hW (c_Hp_orthXplus Λ hU')
    (h_Hp_inf_X hU' hN') c_Th_le_Hp rfl hL'
  have D'' := h_latDet_Psi (Λ := Λ) (F' := F') (F'' := F'') (β := β) hW (c_Hp_orthXplus Λ hU'')
    (h_Hp_inf_X hU'' hN'') c_Th''_le_Hp c_Th''_sup_X hL''
  rw [D', D'']
  obtain ⟨f1, sp1⟩ := j_Pr_lat (c_Th_le_Hp (β := β) (F'' := F'')) an' (h_La_fg hΛ hg hz hz' hG') s'
  obtain ⟨f2, sp2⟩ := j_Pr_lat (c_Th''_le_Hp (β := β) (F' := F')) an'' (h_La_fg hΛ hg hz hz'' hG'') s''
  have q1 := j_finrank_Q (c_Th_le_Hp (β := β) (F'' := F'')) an'
  have q2 := j_finrank_Q (c_Th''_le_Hp (β := β) (F' := F')) an''
  have eTh : finrank E (Th'' Λ F F' F'' β) = finrank E (Th Λ F F' F'' β) := by
    rw [c_finrank_Th'' hU' hN', ← c_finrank_Th hU'' hN'']
  have e1 : finrank E ↥(Hp Λ F F' ⊓ orth S (Th Λ F F' F'' β)) = s0 Λ F F' F'' β k - 1 := by
    unfold s0; omega
  have e2 : finrank E ↥(Hp Λ F F'' ⊓ orth S (Th'' Λ F F' F'' β)) = s0 Λ F F' F'' β k - 1 := by
    unfold s0; omega
  obtain ⟨u, hou, hu0, huQ, hus⟩ := j_exists_orth _ _ e1 (fun x hx hx0 h => hx0 (an' x hx.1 h))
  obtain ⟨w, how, hw0, hwQ, hws⟩ := j_exists_orth _ _ e2 (fun x hx hx0 h => hx0 (an'' x hx.1 h))
  have hpu : ∀ (τ : E →+* ℂ) i, 0 < nrm S τ (u i) :=
    fun τ i => radical_positive_each_embedding Λ hU' hN' hPos τ (u i) (huQ i).1 (hu0 i)
  have hpw : ∀ (τ : E →+* ℂ) i, 0 < nrm S τ (w i) :=
    fun τ i => radical_positive_each_embedding Λ hU'' hN'' hPos τ (w i) (hwQ i).1 (hw0 i)
  have hιu : ∀ x, j_iota u x ∈ Hp Λ F F' ⊓ orth S (Th Λ F F' F'' β) := fun x => by
    rw [← hus, ← j_iota_range]; exact ⟨x, rfl⟩
  have hιw : ∀ y, j_iota w y ∈ Hp Λ F F'' ⊓ orth S (Th'' Λ F F' F'' β) := fun y => by
    rw [← hws, ← j_iota_range]; exact ⟨y, rfl⟩
  have hlw : LinearIndependent E w :=
    LinearMap.linearIndependent_of_isOrthoᵢ (B := S.hT) (LinearMap.isOrthoᵢ_def.2 how) (j_norm_ne hS hpw)
  have hsum : ∀ (x y : Fin (s0 Λ F F' F'' β k - 1) → E),
      ∑ i, star (x i) * ∑ j, (Matrix.of fun i j => bForm β (u i) (w j)) i j * y j =
        bForm β (j_iota u x) (j_iota w y) := by
    intro x y
    rw [j_bForm_iota_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [j_bForm_iota_right]
    rfl
  refine j_main_abs hS hou how hpu hpw f1 f2 (sp1.trans hus.symm) (sp2.trans hws.symm)
    (Matrix.of fun i j => bForm β (u i) (w j)) ?_ g hg ?_ ?_
  ·
    intro h0
    obtain ⟨y, hy0, hBy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hYH := (hιw y).1
    have hall : ∀ X ∈ Hp Λ F F', bForm β X (j_iota w y) = 0 := by
      intro X hX
      rw [← (j_split (c_Th_le_Hp (β := β) (F'' := F'')) an').1] at hX
      obtain ⟨θ, hθ, q, hq, rfl⟩ := Submodule.mem_sup.1 hX
      have hq' : q ∈ LinearMap.range (j_iota u) := by rw [j_iota_range, hus]; exact hq
      obtain ⟨x, rfl⟩ := hq'
      have v1 : bForm β θ (j_iota w y) = 0 :=
        c_b_vanish_left hθ (c_Hp_orthX Λ hU'' hYH) (c_Hp_orthX' Λ hU'' hYH)
      have v2 : bForm β (j_iota u x) (j_iota w y) = 0 := by
        rw [← hsum]
        apply Finset.sum_eq_zero
        intro i _
        have := congrFun hBy i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [this, mul_zero]
      rw [j_bForm_add_left, v1, v2, add_zero]
    have hYT : j_iota w y ∈ Th'' Λ F F' F'' β := hnd.2 _ hYH hall
    have hY0 : j_iota w y = 0 := an'' _ hYH (c_mem_orth.1 (hιw y).2 _ hYT)
    exact hy0 (j_iota_inj hlw (by rw [hY0, map_zero]))
  ·
    intro x y hx hy
    obtain ⟨x', hx', θ, hθ, ex⟩ := Submodule.mem_sup.1 hx.1
    obtain ⟨x'', hx'', θ'', hθ'', ey⟩ := Submodule.mem_sup.1 hy.1
    obtain ⟨o, ho⟩ := c_b_gO hP (c_int_of_unimod hUni) x' hx' x'' hx''
    refine ⟨o, ?_⟩
    rw [hsum, ← ho]
    have a1 : x' = j_iota u x - θ := by rw [← ex]; abel
    have a2 : x'' = j_iota w y - θ'' := by rw [← ey]; abel
    have v1 : bForm β θ x'' = 0 := c_b_vanish_left hθ (c_La_orthX Λ g hx'') (c_La_orthX' Λ g hx'')
    have v2 : bForm β (j_iota u x) θ'' = 0 :=
      c_b_vanish_right hP hθ'' (c_Hp_orthX Λ hU' (hιu x).1) (c_Hp_orthX' Λ hU' (hιu x).1)
    have t1 : bForm β x' x'' = bForm β (j_iota u x) x'' - bForm β θ x'' := by
      rw [← c_bForm_sub_left, ← a1]
    have t2 : bForm β (j_iota u x) x'' = bForm β (j_iota u x) (j_iota w y) - bForm β (j_iota u x) θ'' := by
      rw [← c_bForm_sub_right, ← a2]
    rw [t1, t2, v1, v2]
    ring
  ·
    intro τ x j
    have : ∑ i, star (x i) * (Matrix.of fun i j => bForm β (u i) (w j)) i j = bForm β (j_iota u x) (w j) :=
      (j_bForm_iota_left u x (w j)).symm
    rw [this, ← j_nrm_iota hS hou τ x]
    exact j_b_bound_H hS hP hU' hU'' hPos hPos'' τ (hιu x).1 (hwQ j).1
end Formalism.MainNotions.LatticeGluingRadicals

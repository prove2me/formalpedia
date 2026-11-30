-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.c_rank_Psi_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:17:34.491537+00:00
-- url     : https://prove2.me/submissions/8a216400-e636-4929-bb37-08fbf92f514f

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
import Theorems.hex_e6.hex_66.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_mem_orth
import Theorems.hex_ab.hex_c1.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_symm0
import Theorems.hex_1d.hex_af.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_orth_anti
import Theorems.hex_c9.hex_b6.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_orth_sup
import Theorems.hex_21.hex_75.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_sup_orth_top
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
variable (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hPos : PosX F) {W : Submodule E S.V} {k : ℕ} (hW : WHypG F W k)
    (H ΘH : Submodule E S.V) (M : Submodule (𝓞 E) S.V)
    (h1 : M ≤ toO S H) (h2 : ∀ x ∈ H, ∃ n : 𝓞 E, n ≠ 0 ∧ n • x ∈ M) (h3 : ΘH ≤ H)
    (h4 : ΘH ⊔ Xsp F = Th Λ F F' F'' β ⊔ Xsp F) (h5 : H ≤ orth S (Xplus F))
    (h6 : ∀ x ∈ H, x ∈ Xsp F → x = 0) :
    finrank E (spanE S (Psi Λ F F' F'' β W M)) + finrank E ΘH = finrank E H := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have hHX : H ≤ orth S (Xsp F) := h5.trans (c_orth_anti (c_X_le_Xplus F))
  have hWX : W ≤ orth S (Xsp F) := by
    refine le_trans ?_ (c_orth_anti (c_X_le_Xplus F))
    rw [← hW.1]; exact le_sup_left

  have hoo : orth S ΘH ⊓ orth S (Xsp F) = orth S (Th Λ F F' F'' β) ⊓ orth S (Xsp F) := by
    rw [← c_orth_sup, ← c_orth_sup, h4]
  have hXΘ : Xsp F ≤ orth S ΘH := by
    intro ξ hξ
    rw [c_mem_orth]
    intro x hx
    exact c_symm0 ((c_mem_orth.1 (hHX (h3 hx))) ξ hξ)
  have haniso : ΘH ⊓ orth S ΘH = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    have e : S.hT x x = 0 := (c_mem_orth.1 hx') x hx
    have hxX : x ∈ Xsp F := by
      by_contra hc
      have := hPos τ x (h5 (h3 hx)) hc
      simp [nrm, e] at this
    exact (Submodule.mem_bot E).2 (h6 x (h3 hx) hxX)
  set Q : Submodule E S.V := H ⊓ orth S ΘH with hQ
  have hQdim : finrank E Q + finrank E ΘH = finrank E H := by
    have e1 : ΘH ⊔ Q = H := by
      rw [hQ, inf_comm, ← sup_inf_assoc_of_le _ h3, c_sup_orth_top ΘH haniso, top_inf_eq]
    have e2 : ΘH ⊓ Q = ⊥ := by
      rw [eq_bot_iff, ← haniso]
      exact fun x hx => ⟨hx.1, hx.2.2⟩
    have := Submodule.finrank_sup_add_finrank_inf_eq ΘH Q
    rw [e1, e2, finrank_bot] at this
    omega
  set P : Submodule E S.V := spanE S (Psi Λ F F' F'' β W M) with hP
  have hPW : P ≤ W := by
    refine Submodule.span_le.2 ?_
    have : Psi Λ F F' F'' β W M ≤ toO S W := by
      refine Submodule.span_le.2 ?_
      rintro s ⟨x, _, hs⟩
      exact hs.1.1
    exact this
  have hPX : P ⊓ Xsp F = ⊥ := by
    rw [eq_bot_iff, ← hW.2.1]
    exact fun x hx => ⟨hPW hx.1, hx.2⟩
  have hQX : Q ⊓ Xsp F = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    exact (Submodule.mem_bot E).2 (h6 x hx.1 hx')
  have hle1 : P ≤ Q ⊔ Xsp F := by
    refine Submodule.span_le.2 ?_
    have : Psi Λ F F' F'' β W M ≤ toO S (Q ⊔ Xsp F) := by
      refine Submodule.span_le.2 ?_
      rintro s ⟨x, hx, hs⟩
      have hs2 := hs.2
      rw [← h4] at hs2
      obtain ⟨θ, hθ, ξ, hξ, e⟩ := Submodule.mem_sup.1 hs2
      have hsΘ : s ∈ orth S ΘH := by
        have : s ∈ orth S ΘH ⊓ orth S (Xsp F) := by rw [hoo]; exact ⟨hs.1.2, hWX hs.1.1⟩
        exact this.1
      have es : s = (x - θ) + -ξ := by
        have hx' : x = θ + ξ + s := by rw [e]; abel
        rw [hx']; abel
      have hq : x - θ ∈ Q := by
        refine ⟨H.sub_mem (h1 hx) (h3 hθ), ?_⟩
        have : x - θ = s + ξ := by rw [es]; abel
        rw [this]
        exact (orth S ΘH).add_mem hsΘ (hXΘ hξ)
      show s ∈ Q ⊔ Xsp F
      rw [es]
      exact Submodule.add_mem_sup hq ((Xsp F).neg_mem hξ)
    exact this
  have hle2 : Q ≤ P ⊔ Xsp F := by
    intro q hq
    have hq' : q ∈ W ⊔ Xsp F := by rw [hW.1]; exact h5 hq.1
    obtain ⟨s, hs, ξ, hξ, rfl⟩ := Submodule.mem_sup.1 hq'
    obtain ⟨n, hn, hnM⟩ := h2 _ hq.1
    have hsΘ : s ∈ orth S (Th Λ F F' F'' β) := by
      have h7 : s ∈ orth S ΘH := by
        have := (orth S ΘH).sub_mem hq.2 (hXΘ hξ)
        simpa using this
      have : s ∈ orth S (Th Λ F F' F'' β) ⊓ orth S (Xsp F) := by rw [← hoo]; exact ⟨h7, hWX hs⟩
      exact this.1
    have hproj : IsProjS Λ F F' F'' β W (n • (s + ξ)) (n • s) := by
      refine ⟨⟨(toO S W).smul_mem n hs, (toO S (orth S (Th Λ F F' F'' β))).smul_mem n hsΘ⟩, ?_⟩
      have : n • (s + ξ) - n • s = n • ξ := by rw [smul_add]; abel
      rw [this]
      exact (le_sup_right : Xsp F ≤ Th Λ F F' F'' β ⊔ Xsp F) ((toO S (Xsp F)).smul_mem n hξ)
    have hns : n • s ∈ P :=
      Submodule.subset_span (Submodule.subset_span ⟨_, hnM, hproj⟩)
    have hn1 : algebraMap (𝓞 E) E n ≠ 0 := by
      simpa using (map_ne_zero_iff (algebraMap (𝓞 E) E) (IsFractionRing.injective (𝓞 E) E)).2 hn
    have hsP : s ∈ P := by
      have := P.smul_mem (algebraMap (𝓞 E) E n)⁻¹ hns
      rwa [← algebraMap_smul E n s, smul_smul, inv_mul_cancel₀ hn1, one_smul] at this
    exact Submodule.add_mem_sup hsP hξ
  have hsup : P ⊔ Xsp F = Q ⊔ Xsp F :=
    le_antisymm (sup_le hle1 le_sup_right) (sup_le hle2 le_sup_right)
  have d1 := Submodule.finrank_sup_add_finrank_inf_eq P (Xsp F)
  have d2 := Submodule.finrank_sup_add_finrank_inf_eq Q (Xsp F)
  rw [hPX, finrank_bot] at d1
  rw [hQX, finrank_bot, ← hsup] at d2
  omega
end Formalism.MainNotions.LatticeGluingRadicals

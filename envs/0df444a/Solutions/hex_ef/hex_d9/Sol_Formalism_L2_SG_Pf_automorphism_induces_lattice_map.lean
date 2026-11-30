-- Prove2me | solution 1 for Formalism.L2.SG.Pf.automorphism_induces_lattice_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:46:07.257754+00:00
-- url     : https://prove2.me/submissions/58e0c482-9dbc-465e-8c1a-f0c988f7cdc8

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_22.hex_48.Thm_Formalism_L2_SG_Pf_gmap_apply_mem
import Theorems.hex_b6.hex_1d.Thm_Formalism_L2_SG_Pf_frame_last_sat
import Theorems.hex_87.hex_d6.Thm_Formalism_L2_SG_Pf_frame_castSucc_sat
import Theorems.hex_dd.hex_22.Thm_Formalism_L2_SG_Pf_pj_f
import Theorems.hex_5e.hex_77.Thm_Formalism_L2_SG_Pf_bmap_isom
import Theorems.hex_06.hex_b6.Thm_Formalism_L2_SG_Pf_bmap_sub_mem
import Theorems.hex_0e.hex_77.Thm_P2M_Formalism_L2_SG_Pf_Xa_r__bfda22a3310e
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) : AutFInduces D u F0 Λ := by
  rintro - ⟨f, L, hff, hef, hLp, hzL, hΛ⟩
  have hee : ∀ a b, (VS D).hT (F0.e a) (F0.e b) = 0 := F0.e_iso
  have hLΛ : L ≤ Λ := by rw [hΛ]; exact le_sup_right.trans le_sup_left
  have hpjΛ : ∀ v ∈ Λ, pj F0.e f v ∈ L := by
    have h : Λ ≤ L.comap ((pj F0.e f).restrictScalars (𝓞 D.host.E)) := by
      rw [hΛ]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [latSpan, Submodule.span_le]
        rintro _ ⟨a, x, -, rfl⟩
        show pj F0.e f (x • F0.e a) ∈ L
        rw [map_smul, pj_e hee hef, smul_zero]
        exact L.zero_mem
      · intro l hl
        show pj F0.e f l ∈ L
        rw [pj_perp l (fun a => hLp l hl a)]
        exact hl
      · rw [latSpan, Submodule.span_le]
        rintro _ ⟨a, x, -, rfl⟩
        show pj F0.e f (x • f a) ∈ L
        rw [map_smul, pj_f hff hef, smul_zero]
        exact L.zero_mem
    exact fun v hv => h hv
  have hbΛ : ∀ δ : (VS D).V ≃ₗ[D.host.E] (VS D).V, (∀ x ∈ Λ, δ x ∈ Λ) → ∀ v ∈ Λ, bmap F0.e f δ v ∈ Λ := by
    intro δ hδ v hv
    rw [bmap_apply]
    exact Λ.add_mem (Λ.sub_mem hv (hLΛ (hpjΛ v hv))) (hLΛ (hpjΛ _ (hδ _ (hLΛ (hpjΛ v hv)))))
  have hzp : pj F0.e f F0.z = F0.z := pj_perp _ (hLp _ hzL)
  ext φ
  constructor
  · rintro ⟨γ, ⟨hγi, hγX, hγz⟩, hγΛ, hφ⟩
    have hXX : (F0.X).map (γ : (VS D).V →ₗ[D.host.E] (VS D).V) = F0.X := by
      rw [← Xa_r' F0]; exact hγX _
    have hX : ∀ x ∈ Submodule.span D.host.E (Set.range F0.e), γ x ∈ Submodule.span D.host.E (Set.range F0.e) :=
      fun x hx => by
        change γ x ∈ F0.X
        rw [← hXX]
        exact Submodule.mem_map_of_mem hx
    have hX' : ∀ x ∈ Submodule.span D.host.E (Set.range F0.e),
        γ.symm x ∈ Submodule.span D.host.E (Set.range F0.e) := fun x hx => by
      change x ∈ F0.X at hx
      rw [← hXX, Submodule.mem_map_equiv] at hx
      exact hx
    have hγΛ1 : ∀ y ∈ Λ, γ y ∈ Λ := fun y hy => by
      rw [← hγΛ]; exact (gmap_apply_mem γ Λ y).2 hy
    have hγΛ2 : ∀ y ∈ Λ, γ.symm y ∈ Λ := fun y hy => by
      have h := hy
      rw [← hγΛ, mem_gmap_iff] at h
      exact h
    let β := bEquiv hee hff hef γ hγi hX hX'
    have hβ : ∀ v, β v = bmap F0.e f γ v := fun v => rfl
    have hβs : ∀ v, β.symm v = bmap F0.e f γ.symm v := fun v => rfl
    have hβe : ∀ i, β (F0.e i) = F0.e i := fun i => by
      rw [hβ, bmap_apply, pj_e hee hef, sub_zero, map_zero, map_zero, add_zero]
    have hβz : β F0.z = F0.z := by
      rw [hβ, bmap_apply, hzp, sub_self, zero_add, hγz, hzp]
    refine ⟨β, ⟨⟨?_, ?_⟩, fun a => ?_, hβz⟩, ?_⟩
    · intro v v'
      rw [hβ, hβ]
      exact bmap_isom hee hff hef γ hγi hX' v v'
    · ext x
      rw [mem_gmap_iff, hβs]
      constructor
      · intro hx
        have := hbΛ γ hγΛ1 _ hx
        rwa [← hβ, ← hβs, LinearEquiv.apply_symm_apply] at this
      · intro hx
        exact hbΛ γ.symm hγΛ2 x hx
    · refine Fin.lastCases ?_ (fun i => ?_) a
      · show β (F0.fvec (Fin.last _)) = F0.fvec (Fin.last _)
        simp only [FlagG.fvec, Fin.snoc_last]
        exact hβz
      · show β (F0.fvec (Fin.castSucc i)) = F0.fvec (Fin.castSucc i)
        simp only [FlagG.fvec, Fin.snoc_castSucc]
        exact hβe i
    · intro x hx
      have hx0 : ∀ y ∈ F0.X, (VS D).hT y x.1 = 0 := x.2
      have hγx : γ x.1 ∈ perpS (VS D) F0.X := by
        show ∀ y ∈ F0.X, (VS D).hT y (γ x.1) = 0
        intro y hy
        have := isom_apply hγi (γ.symm y) x.1
        rw [LinearEquiv.apply_symm_apply] at this
        rw [this]
        exact hx0 _ (hX' y hy)
      rw [hφ x hγx, Submodule.Quotient.eq]
      exact bmap_sub_mem hee γ hγi hX hX' hef x.1 (fun a => hx0 _ (Submodule.subset_span ⟨a, rfl⟩))
  · rintro ⟨β, hβ, hφ⟩
    have hβe : ∀ i, β (F0.e i) = F0.e i := fun i => by
      have := hβ.2.1 (Fin.castSucc i)
      rwa [frame_castSucc_sat] at this
    have hβz : β F0.z = F0.z := by
      have := hβ.2.1 (Fin.last _)
      rwa [frame_last_sat] at this
    refine ⟨β, ⟨hβ.1.1, fun j => ?_, hβz⟩, hβ.1.2, hφ⟩
    rw [FlagG.Xa, Submodule.map_span, Set.image_image]
    congr 1
    exact Set.image_congr fun i _ => hβe i
end Formalism.L2.SG.Pf

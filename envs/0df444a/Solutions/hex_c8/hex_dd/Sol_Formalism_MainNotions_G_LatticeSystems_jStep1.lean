-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jStep1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:20:19.75116+00:00
-- url     : https://prove2.me/submissions/c7c016cf-0c35-47d2-a921-c5c8734f3c0c

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_f9.hex_2b.Thm_Formalism_MainNotions_G_LatticeSystems_nt_map_inv
import Theorems.hex_b0.hex_a3.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_nt_map_inv__589a6d1dcd10
import Theorems.hex_e2.hex_2f.Thm_Formalism_MainNotions_G_LatticeSystems_nt_edge_map
import Theorems.hex_21.hex_47.Thm_Formalism_MainNotions_G_LatticeSystems_restNat_proved
import Theorems.hex_31.hex_65.Thm_Formalism_MainNotions_G_LatticeSystems_js_div
import Theorems.hex_6f.hex_c3.Thm_Formalism_MainNotions_G_LatticeSystems_js_free
import Theorems.hex_d1.hex_f2.Thm_Formalism_MainNotions_G_LatticeSystems_js_upd_self
import Theorems.hex_ce.hex_bd.Thm_Formalism_MainNotions_G_LatticeSystems_js_upd_ne
import Theorems.hex_2e.hex_03.Thm_Formalism_MainNotions_G_LatticeSystems_js_upd_eq
import Theorems.hex_99.hex_ac.Thm_Formalism_MainNotions_G_LatticeSystems_js_smul_upd
import Theorems.hex_aa.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_js_upd_lat
import Theorems.hex_38.hex_d2.Thm_Formalism_MainNotions_G_LatticeSystems_js_val
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (h1 : G.TrivStab) (hE : JEquiv G) (hD : JDelta G)
    (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) (E : ℕ) : JStep1 G t B E := by
  classical
  obtain ⟨_, _, dMem, dApp, _, dZero, _, _⟩ := hD
  intro v hv i L hL L'' hedge ξ hξ h2
  have hs : vertexLabel B v = Slot.dual := by simp [vertexLabel, hv]
  have hposition : Function.update (vertexLabel B) v Slot.dual = vertexLabel B := by
    rw [← hs]; exact Function.update_eq_self v _
  have hlatx : G.P.IsLatTup (upd G L v L'') := js_upd_lat G L hL v L'' hedge.1
  have hF : delta G i (upd G L v L'') ξ ∈ latSys G t (Function.update (vertexLabel B) v Slot.ball) :=
    dMem _ (hE t _) i _ hlatx ξ hξ
  have hyJ : G.yv v (delta G i (upd G L v L'') ξ) ∈ JBof G t B :=
    Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem hv (Submodule.subset_span ⟨_, hF, rfl⟩))
  have hyM : G.yv v (delta G i (upd G L v L'') ξ) ∈ MBof G t B := by
    have := restNat_proved G B t (vertexLabel B) v hv _ hF
    rwa [hposition] at this
  have hdM : delta G i L (((p : G.Kf) ^ G.P.ArV v) • ξ) ∈ MBof G t B :=
    dMem _ (hE t _) i L hL _ (js_val G t B v hv L L'' hedge ξ hξ)
  have hpt : ∀ i' L1, G.P.IsLatTup L1 →
      (delta G i L (((p : G.Kf) ^ G.P.ArV v) • ξ) - G.yv v (delta G i (upd G L v L'') ξ)) i' L1 ∈
        sc G ((p : G.O) ^ E) (sysOf G t (vertexLabel B) L1) := by
    intro i' L1 hL1
    have hy : G.yv v (delta G i (upd G L v L'') ξ) i' L1 = ((p : G.Kf) ^ G.P.ArV v) •
        ∑ A ∈ ef_E G.P v (L1 v), delta G i (upd G L v L'') ξ i' (upd G L1 v A) :=
      ef_yv_eq G.P v (delta G i (upd G L v L'') ξ i') L1
    show delta G i L (((p : G.Kf) ^ G.P.ArV v) • ξ) i' L1 -
      G.yv v (delta G i (upd G L v L'') ξ) i' L1 ∈ _
    rw [hy]
    by_cases hi : i' = i
    · subst hi
      have key : ∀ A ∈ ef_E G.P v (L1 v),
          (∀ γ : (G.lev i').Γ, L1 = (G.lev i').smul γ L →
            A ≠ L''.map (nt_phi (G.P.W v) ((G.lev i').act v γ))) →
          ((p : G.Kf) ^ G.P.ArV v) • delta G i' (upd G L v L'') ξ i' (upd G L1 v A) ∈
            sc G ((p : G.O) ^ E) (sysOf G t (vertexLabel B) L1) := by
        intro A hA hne
        have hEA : IsEdge p (G.P.n' v) G.P.r ⟨A, L1 v⟩ :=
          (Set.Finite.mem_toFinset (ef_places_finite G.P v (L1 v))).1 hA
        by_cases hγ : ∃ γ : (G.lev i').Γ, upd G L1 v A = (G.lev i').smul γ (upd G L v L'')
        · obtain ⟨γ, hγ⟩ := hγ
          have hx := hγ.trans (js_smul_upd G i' γ v L L'')
          have hAeq : A = L''.map (nt_phi (G.P.W v) ((G.lev i').act v γ)) := by
            have := congrFun hx v
            rwa [js_upd_self, js_upd_self] at this
          have hother : ∀ u, u ≠ v → L1 u = (G.lev i').smul γ L u := by
            intro u hu
            have := congrFun hx u
            rwa [js_upd_ne _ _ _ _ u hu, js_upd_ne _ _ _ _ u hu] at this
          have hE' : IsEdge p (G.P.n' v) G.P.r
              ⟨L'', (L1 v).map (nt_phi (G.P.W v) ((G.lev i').act v γ)⁻¹)⟩ := by
            have := nt_edge_map p (G.P.n' v) G.P.r ((G.lev i').act v γ)⁻¹ A (L1 v) hEA
            rw [hAeq, nt_map_inv] at this
            exact this
          have hL1' : (G.lev i').smul γ
              (upd G L v ((L1 v).map (nt_phi (G.P.W v) ((G.lev i').act v γ)⁻¹))) = L1 := by
            rw [js_smul_upd, nt_map_inv']
            funext u
            by_cases huv : u = v
            · subst huv
              exact js_upd_self _ _ _ _
            · rw [js_upd_ne _ _ _ _ u huv]
              exact (hother u huv).symm
          by_cases hL' : (L1 v).map (nt_phi (G.P.W v) ((G.lev i').act v γ)⁻¹) = L v
          · exfalso
            apply hne γ _ hAeq
            rw [hL', js_upd_eq] at hL1'
            exact hL1'.symm
          · obtain ⟨η, hη, hηe⟩ := h2 _ hE' hL'
            have hηe' : (p : G.O) ^ E • η = ((p : G.Kf) ^ G.P.ArV v) • ξ := hηe
            have h3 := hE t (vertexLabel B) i' γ _ (js_upd_lat G L hL v _ hE'.2.1) η hη
            rw [hL1'] at h3
            refine ⟨_, h3, ?_⟩
            show (p : G.O) ^ E • (((G.lev i').χ γ : G.O) • (G.lev i').actX γ η) = _
            rw [hγ, dApp i' _ γ ξ hlatx]
            have e3 : (G.lev i').actX γ (((p : G.Kf) ^ G.P.ArV v) • ξ) =
                ((p : G.Kf) ^ G.P.ArV v) • (G.lev i').actX γ ξ := map_smul _ _ _
            have e4 : (G.lev i').actX γ ((p : G.O) ^ E • η) = (p : G.O) ^ E • (G.lev i').actX γ η :=
              LinearMap.map_smul_of_tower _ _ _
            calc (p : G.O) ^ E • (((G.lev i').χ γ : G.O) • (G.lev i').actX γ η)
                = ((G.lev i').χ γ : G.O) • ((p : G.O) ^ E • (G.lev i').actX γ η) := smul_comm _ _ _
              _ = ((G.lev i').χ γ : G.O) • (G.lev i').actX γ (((p : G.Kf) ^ G.P.ArV v) • ξ) := by
                  rw [← e4, hηe']
              _ = ((G.lev i').χ γ : G.O) • (((p : G.Kf) ^ G.P.ArV v) • (G.lev i').actX γ ξ) := by rw [e3]
              _ = ((p : G.Kf) ^ G.P.ArV v) • (((G.lev i').χ γ : G.O) • (G.lev i').actX γ ξ) :=
                  smul_comm _ _ _
        · rw [dZero i' _ ξ i' _ (Or.inr hγ), smul_zero]
          exact Submodule.zero_mem _
      by_cases horb : ∃ γ0 : (G.lev i').Γ, L1 = (G.lev i').smul γ0 L
      · obtain ⟨γ0, h0⟩ := horb
        have hA0 : L''.map (nt_phi (G.P.W v) ((G.lev i').act v γ0)) ∈ ef_E G.P v (L1 v) := by
          refine (Set.Finite.mem_toFinset (ef_places_finite G.P v (L1 v))).2 ?_
          have := nt_edge_map p (G.P.n' v) G.P.r ((G.lev i').act v γ0) L'' (L v) hedge
          rw [h0]
          exact this
        have e1 : delta G i' L (((p : G.Kf) ^ G.P.ArV v) • ξ) i' L1 = ((p : G.Kf) ^ G.P.ArV v) •
            delta G i' (upd G L v L'') ξ i'
              (upd G L1 v (L''.map (nt_phi (G.P.W v) ((G.lev i').act v γ0)))) := by
          have e2 : upd G L1 v (L''.map (nt_phi (G.P.W v) ((G.lev i').act v γ0))) =
              (G.lev i').smul γ0 (upd G L v L'') := by
            rw [js_smul_upd, h0]
          rw [e2, dApp i' _ γ0 ξ hlatx, h0, dApp i' L γ0 _ hL, map_smul, smul_comm]
        rw [← Finset.add_sum_erase _ _ hA0, smul_add, ← sub_sub, e1, sub_self, zero_sub, Finset.smul_sum]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun A hA => ?_)
        refine key A (Finset.mem_of_mem_erase hA) fun γ hγ hAeq => ?_
        have hγ0 : γ = γ0 := js_free G h1 i' γ γ0 L hL (hγ.symm.trans h0)
        rw [hγ0] at hAeq
        exact (Finset.ne_of_mem_erase hA) hAeq
      · rw [dZero i' L _ i' L1 (Or.inr horb), zero_sub, Finset.smul_sum]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun A hA =>
          key A hA fun γ hγ => absurd ⟨γ, hγ⟩ horb)
    · rw [dZero i L _ i' L1 (Or.inl hi), zero_sub, Finset.smul_sum]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun A _ => ?_)
      rw [dZero i _ ξ i' _ (Or.inl hi), smul_zero]
      exact Submodule.zero_mem _
  have hW := js_div G v (sysOf G t (vertexLabel B)) E _ (Submodule.sub_mem _ hdM hyM) hpt
  have hsplit : delta G i L (((p : G.Kf) ^ G.P.ArV v) • ξ) =
      G.yv v (delta G i (upd G L v L'') ξ) +
        (delta G i L (((p : G.Kf) ^ G.P.ArV v) • ξ) - G.yv v (delta G i (upd G L v L'') ξ)) := by
    abel
  rw [hsplit]
  exact Submodule.add_mem_sup hyJ hW
end Formalism.MainNotions.G.LatticeSystems

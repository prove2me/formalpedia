-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.TtL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:38:03.071403+00:00
-- url     : https://prove2.me/submissions/fa14863a-7290-49b6-bbcb-cf92ed07a5cf

import Definitions.hex_d7.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InLatCSmulC
import Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
import Theorems.hex_ff.hex_98.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_pN_zero
import Theorems.hex_da.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vB_vJ
import Theorems.hex_eb.hex_11.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vJ_vB
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable {X}
variable (X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (J : ℕ) (i0 : X.Pl → ℕ) (c' : X.Lv.comp J) (T : Submodule X.G.O (X.Pj J).Xsp) (F : X.Fm J) :
    ∀ (vs : List X.Pl), vs.Nodup → ∀ (a : X.G.Kf) (Lc : (X.Pj J).Tup),
      (∀ L'', ERel X J (fun v => if v ∈ vs then i0 v else 0) L'' Lc →
        (a * (vs.map (pN X J i0)).prod) • F c' L'' ∈ T) →
      a • TtL X J i0 vs F c' Lc ∈ T := by
  intro vs
  induction vs with
  | nil =>
    intro _ a Lc H
    have := H Lc (fun v' => Or.inl ⟨by simp, rfl⟩)
    simpa [TtL] using this
  | cons v vs ih =>
    intro hnd a Lc H
    have hv : v ∉ vs := (List.nodup_cons.mp hnd).1
    have hnd' : vs.Nodup := (List.nodup_cons.mp hnd).2
    have hT : TtL X J i0 (v :: vs) F = X.Tt v (i0 v) J (TtL X J i0 vs F) := rfl
    rw [hT]
    by_cases h0 : i0 v = 0
    · unfold Sys.Tt
      rw [if_pos h0]
      apply ih hnd' a Lc
      intro L'' hrel
      have hfun : (fun u => if u ∈ v :: vs then i0 u else 0) = (fun u => if u ∈ vs then i0 u else 0) := by
        funext u
        by_cases hu : u = v
        · subst hu; simp [h0, hv]
        · simp [hu]
      have := H L'' (by rw [hfun]; exact hrel)
      rwa [List.map_cons, List.prod_cons, pN_zero X J i0 v h0, one_mul] at this
    · unfold Sys.Tt
      rw [if_neg h0]
      show a • ((p : X.G.Kf) ^ (Nprime (X.G.P.lam0 v) (X.w v) J (i0 v)) •
        ∑ᶠ (L1 : Submodule ((X.Pj J).W (X.vJ J v)) (Fin ((X.Pj J).m + 1) → (X.Pj J).Qq (X.vJ J v)))
          (_ : IsEdge p ((X.Pj J).n' (X.vJ J v)) (i0 v) ⟨L1, Lc (X.vJ J v)⟩),
          TtL X J i0 vs F c' (Function.update Lc (X.vJ J v) L1)) ∈ T
      rw [smul_smul]
      refine finsum_induction (fun x => (a * (p : X.G.Kf) ^ (Nprime (X.G.P.lam0 v) (X.w v) J (i0 v))) • x ∈ T)
        (by rw [smul_zero]; exact T.zero_mem) (fun x y hx hy => by rw [smul_add]; exact T.add_mem hx hy) ?_
      intro L1
      refine finsum_induction (fun x => (a * (p : X.G.Kf) ^ (Nprime (X.G.P.lam0 v) (X.w v) J (i0 v))) • x ∈ T)
        (by rw [smul_zero]; exact T.zero_mem) (fun x y hx hy => by rw [smul_add]; exact T.add_mem hx hy) ?_
      intro hE
      apply ih hnd'
      intro L'' hrel
      have := H L'' ?_
      · rwa [List.map_cons, List.prod_cons, ← mul_assoc] at this
      · intro v'
        by_cases hv' : v' = X.vJ J v
        · subst hv'
          right
          have h1 := hrel (X.vJ J v)
          simp only [vB_vJ, if_neg hv] at h1
          rcases h1 with ⟨_, h1⟩ | ⟨h1, _⟩
          · simp only [vB_vJ, List.mem_cons, true_or, if_true]
            refine ⟨Nat.one_le_iff_ne_zero.mpr h0, ?_⟩
            have e1 : Function.update (β := fun a => Submodule ((X.Pj J).W a) (Fin ((X.Pj J).m + 1) → (X.Pj J).Qq a))
                Lc (X.vJ J v) L1 (X.vJ J v) = L1 := Function.update_self _ _ _
            have h1' : L'' (X.vJ J v) = L1 := h1.trans e1
            rw [h1']
            exact hE
          · omega
        · have hne : X.vB J v' ≠ v := by
            intro h
            apply hv'
            rw [← h, vJ_vB]
          have e2 : Function.update (β := fun a => Submodule ((X.Pj J).W a) (Fin ((X.Pj J).m + 1) → (X.Pj J).Qq a))
              Lc (X.vJ J v) L1 v' = Lc v' := Function.update_of_ne hv' _ _
          have hval : (if X.vB J v' ∈ v :: vs then i0 (X.vB J v') else 0) =
              (if X.vB J v' ∈ vs then i0 (X.vB J v') else 0) := by
            simp only [List.mem_cons, hne, false_or]
          show (if X.vB J v' ∈ v :: vs then i0 (X.vB J v') else 0) = 0 ∧ L'' v' = Lc v' ∨
            1 ≤ (if X.vB J v' ∈ v :: vs then i0 (X.vB J v') else 0) ∧
              IsEdge p ((X.Pj J).n' v') (if X.vB J v' ∈ v :: vs then i0 (X.vB J v') else 0) ⟨L'' v', Lc v'⟩
          rw [hval]
          rcases hrel v' with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨ha, hb.trans e2⟩
          · exact Or.inr ⟨ha, (congrArg (fun Z => IsEdge p ((X.Pj J).n' v')
              (if X.vB J v' ∈ vs then i0 (X.vB J v') else 0) ⟨L'' v', Z⟩) e2).mp hb⟩
end Formalism.MainNotions.FormalGroupSystem.Pf

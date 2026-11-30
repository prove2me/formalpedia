-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.det_seen_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:52:21.561992+00:00
-- url     : https://prove2.me/submissions/6b766914-0cad-4f73-94a6-7c9c8d628fe4

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Theorems.hex_b8.hex_ba.Thm_GlobalTheory_LoopC_Partner_idx_le_of_rel
import Theorems.hex_33.hex_12.Thm_GlobalTheory_LoopC_Partner_det_sq
import Theorems.hex_f9.hex_15.Thm_GlobalTheory_LoopC_Partner_mem_seen
import Theorems.hex_0f.hex_dc.Thm_GlobalTheory_LoopC_Partner_span_seen
import Theorems.hex_5f.hex_9c.Thm_GlobalTheory_LoopC_Partner_seen_le_L0X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3d.hex_9e.Thm_Formalism_MainNotions_hT_swap_zero
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_cc.hex_18.Thm_GlobalTheory_Mass_RowPerp_exists_sub_mem
import Theorems.hex_4e.hex_ca.Thm_GlobalTheory_Mass_RowPerp_swap_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open Formalism.MainNotions.S.Cnt GlobalTheory.Mass
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Λ : LatV D}
namespace GlobalTheory.LoopC.Partner
theorem _root_.solution {T : D.host.E} (F : Fg D T) (hΛ : Submodule.IsLattice D.host.E Λ)
    (hu : Formalism.HermitianLatticesTheory.IsUnimodular (hS D).hT Λ) (hW : WHyp D F (Wsp D)) (hp : IsPosDef (D.sp.X 0).hT)
    (hL0 : IsIntLat (D.sp.X 0).hT (L0X D Λ F)) (M : LatV D) (hM : M ≤ Λ) (hX : Xplus F ≤ spanE (hS D) M)
    (hn : spanE (hS D) M ⊓ orth (hS D) (spanE (hS D) M) = ⊥) :
    detW D (seen D F (Λ ⊓ toO (hS D) (orth (hS D) (spanE (hS D) M)))) ≤ latDet (hS D) M := by
  have hm : 0 < D.R.m := lt_of_lt_of_le (by norm_num) D.R.two_le_m
  set U := spanE (hS D) M with hU
  set P := seen D F (Λ ⊓ toO (hS D) (orth (hS D) U)) with hP
  have hH : orth (hS D) U ≤ orth (hS D) (Xplus F) := fun v hv =>
    (mem_orth_iff _ _).2 fun x hx => (mem_orth_iff _ _).1 hv x (hX hx)
  have hPL : P ≤ L0X D Λ F := seen_le_L0X F _ hH
  have hint : ∀ x ∈ Λ, ∀ y ∈ Λ, (hS D).hT x y ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := fun x hx y hy => by
    rw [← hu, Formalism.HermitianLatticesTheory.dualBasic_mem_dual] at hy
    exact hy x hx
  obtain ⟨m0, m1⟩ := det_sq (hS D).hT D.sp.cm.cmUnram (hS D).herm M (hΛ.fg.of_le hM)
    (fun x hx y hy => hint x (hM hx) y (hM hy))
    (fun x hx H => (Submodule.mem_bot _).1 (hn.le ⟨hx, (mem_orth_iff _ _).2 H⟩))
  obtain ⟨-, p1⟩ := det_sq (D.sp.X 0).hT D.sp.cm.cmUnram (D.sp.X 0).herm P (hL0.1.fg.of_le hPL)
    (fun x hx y hy => hL0.2 x (hPL hx) y (hPL hy)) (fun x hx H => by
      by_contra h0
      obtain ⟨τ⟩ : Nonempty (D.host.E →+* ℂ) := inferInstance
      have := hp τ x h0
      simp [H x hx] at this)
  rw [detW, latDet, p1, m1]
  refine Real.sqrt_le_sqrt (Nat.cast_le.2 (idx_le_of_rel _ _ _ _
    (fun w v => ∃ θ ∈ orth (hS D) U, D.sp.iXY 0 w - θ ∈ Xsp F ∧ θ - v ∈ Λ) (fun w hw => ?_) ?_ m0))
  · have h1 : w ∈ Submodule.span D.host.E (P : Set (D.sp.X 0).V) := hw.2
    rw [hP, span_seen F hΛ] at h1
    obtain ⟨θ, hθ, x, hx, e⟩ := Submodule.mem_sup.1 h1
    obtain ⟨l, hl, hlU⟩ := RowPerp.exists_sub_mem (hS D).herm (hS D).nondeg hΛ hu U θ fun y hy hyU => by
      have hyH := (mem_orth_iff _ _).2 hyU
      obtain ⟨_, ⟨p, rfl⟩, x', hx', e'⟩ := Submodule.mem_sup.1 (hW.1.ge (hH hyH))
      have hpP : p ∈ P := (mem_seen F _ p).2 ⟨y, ⟨hy, hyH⟩, by rw [← e']; simpa using hx'⟩
      have h2 := (Formalism.HermitianLatticesTheory.dualBasic_mem_dual _ _ _).1 hw.1 p hpP
      refine RowPerp.swap_mem (hS D).herm ?_
      have a1 : (hS D).hT x' θ = 0 := (mem_orth_iff _ _).1 (hH hθ) x' (Submodule.mem_sup_left hx')
      have a2 : (hS D).hT (D.sp.iXY 0 p) x = 0 := hT_swap_zero
        ((mem_orth_iff _ _).1 (hW.1.le (Submodule.mem_sup_left ⟨p, rfl⟩)) x (Submodule.mem_sup_left hx))
      rwa [← D.sp.iXY_isom 0 hm, ← e, map_add, a2, ← a1, ← LinearMap.add_apply, ← map_add, e'] at h2
    refine ⟨θ - l, ⟨(Formalism.HermitianLatticesTheory.dualBasic_mem_dual _ _ _).2 fun y hy => ?_, hlU⟩, θ, hθ, ?_, by simpa using hl⟩
    · rw [map_sub, (mem_orth_iff _ _).1 hθ y (Submodule.subset_span hy), zero_sub]
      exact Submodule.neg_mem _ (hint y (hM hy) l hl)
    · rw [← e]
      simpa using hx
  · rintro w w' v v' ⟨θ, a1, a2, a3⟩ ⟨θ', b1, b2, b3⟩ h
    refine (mem_seen F _ _).2 ⟨θ' - θ, ⟨?_, Submodule.sub_mem _ b1 a1⟩, ?_⟩
    · have e : θ' - θ = θ' - v' - (θ - v) + (-v + v') := by abel
      rw [e]
      exact Λ.add_mem (Λ.sub_mem b3 a3) (hM h)
    · convert (Xsp F).sub_mem b2 a2 using 1
      rw [map_add, map_neg]
      abel
end GlobalTheory.LoopC.Partner

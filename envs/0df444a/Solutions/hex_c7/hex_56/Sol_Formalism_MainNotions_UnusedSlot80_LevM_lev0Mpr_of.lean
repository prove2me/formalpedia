-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevM.lev0Mpr_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:00:06.844109+00:00
-- url     : https://prove2.me/submissions/6038f624-7a60-4cd5-b17d-129bb79a036c

import Definitions.hex_91.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelOneUniformizerCoeffVanish
import Definitions.hex_59.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfLevelZeroParts
import Definitions.hex_67.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelSeriesFirstFactorOrderOne
import Theorems.hex_70.hex_2b.Thm_Formalism_MainNotions_UnusedSlot80_LevM_lev_prod_ps
import Theorems.hex_28.hex_b5.Thm_Formalism_MainNotions_UnusedSlot80_LevM_LB_delta
import Theorems.hex_77.hex_a2.Thm_Formalism_MainNotions_UnusedSlot80_LevM_dg_core
import Theorems.hex_01.hex_f7.Thm_Formalism_MainNotions_UnusedSlot80_LevM_first_factor_power_isUnit_etale
import Theorems.hex_90.hex_5d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LevM_q__mem_210c41b9f77d
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_a5.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_mono
import Theorems.hex_41.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smulS
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul
import Theorems.hex_39.hex_96.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_lev_q_simple
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_89.hex_8f.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_hs_ge
import Theorems.hex_b7.hex_0c.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_hs_le_h
import Theorems.hex_10.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_two_h_lt
import Theorems.hex_96.hex_c8.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_p_ne_zero
import Theorems.hex_30.hex_83.Thm_Formalism_MainNotions_UnusedSlot80_LevC_Ctx_hCA
import Theorems.hex_f5.hex_f1.Thm_Formalism_MainNotions_UnusedSlot80_LevC_fil_low
import Theorems.hex_c4.hex_2c.Thm_Formalism_MainNotions_UnusedSlot80_LevC_horTr_exists
import Theorems.hex_7e.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lA_mem
import Theorems.hex_89.hex_6a.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lE_eq
import Theorems.hex_ca.hex_e5.Thm_Formalism_MainNotions_UnusedSlot80_LevC_lam_succ
import Theorems.hex_8e.hex_b8.Thm_Formalism_MainNotions_UnusedSlot80_LevC_mem_of_sec_eq
import Theorems.hex_25.hex_66.Thm_Formalism_MainNotions_UnusedSlot80_LevC_q_unit
import Theorems.hex_74.hex_6e.Thm_Formalism_MainNotions_UnusedSlot80_LevC_repVV_iff
import Theorems.hex_32.hex_5a.Thm_Formalism_MainNotions_UnusedSlot80_LevC_tau_over
import Theorems.hex_27.hex_88.Thm_Formalism_MainNotions_UnusedSlot80_LevE_expFrame0_of
import Theorems.hex_d3.hex_60.Thm_Formalism_MainNotions_UnusedSlot80_LevE_hor_mem
import Theorems.hex_24.hex_92.Thm_Formalism_MainNotions_UnusedSlot80_LevE_levB_smul
import Theorems.hex_94.hex_29.Thm_Formalism_MainNotions_UnusedSlot80_LevE_smulS_congr_lt
import Theorems.hex_b2.hex_47.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filCris_anti
import Theorems.hex_4a.hex_a4.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_anti
import Theorems.hex_e0.hex_cd.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_pow_apply_succ
import Theorems.hex_36.hex_fd.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_win_sub
import Theorems.hex_ab.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_gen
import Theorems.hex_0b.hex_56.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_inMultiple_zero
import Theorems.hex_27.hex_c7.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_lA_mem
import Theorems.hex_64.hex_a1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_smul_cancel
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_95.hex_8e.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ArcC_lam_mem_A__201674a60459
import Theorems.hex_68.hex_40.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow___2514f0850fd6
import Theorems.hex_f6.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers_ps_mem_A__f9d601f1e702
import Theorems.hex_91.hex_a9.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatPW_letE_mem_A__2af2124665f3
import Theorems.hex_75.hex_1f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW__D_smulA__1cb2a29d54bc
import Theorems.hex_0e.hex_7d.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR___A__460f1b0d830e
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevM
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Pv.LocalLengthBound.Ser TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
variable {levB : ∀ T : LocLat G Qp LL O, ZMod n → LL → ↥(W.N T) →+ (ℤ → T.V ⊗[Qp] B)}
variable [IsDomain O]
namespace Formalism.MainNotions.UnusedSlot80.LevM
theorem _root_.solution [NeZero n] (C : Formalism.MainNotions.UnusedSlot80.LevC.Ctx W) (Ti : Formalism.MainNotions.UnusedSlot80.LevE.Comparison₂ W levB)
    (hmem : ∀ (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL) (x : ↥(W.N T)) (k : ℤ),
      levB T i ζ x k ∈ DcrisL PD T.ρ (W.emb i))
    (hMC : Formalism.MainNotions.N.Pv.LocalLengthBound.MemCrit W) (A : ArcP n) (hA : A.OK) (c' : ZMod n) (hc' : c' ∈ A.cuts)
    (T : LocLat G Qp LL O) (hT : Win W A T) {d : ℕ} (b : Fin d → W.DD T) (sol : Fin d → ℕ → Fin d → LL)
    (hb : IsHor W T c' b sol) (e : ℕ) : Formalism.MainNotions.UnusedSlot80.LevC.LevelZeroModPRefined A c' e T b sol := by
  intro x k f hxP hrep hfr0 hSk
  obtain ⟨κ, hS⟩ := hSk
  set a : ZMod n := c' + (e : ZMod n) with hadef
  set a' : ZMod n := c' + ((e + 1 : ℕ) : ZMod n) with ha'def
  have ha' : a' = a + 1 := by rw [ha'def, hadef]; push_cast; ring
  set H : ℕ := A.Hs a' (e + 1) 0 with hHdef
  set U : LetA O n := Formalism.MainNotions.UnusedSlot80.LevC.LamUp W A c' e with hUdef
  set Λ' : LetA O n := abelian₂ W A a' (e + 1) with hΛ'def
  have hlam : Λ' = ps W 0 ^ H * U := Formalism.MainNotions.UnusedSlot80.LevC.lam_succ W A c' e
  have hUΔ : U ∈ W.AΔ := Formalism.MainNotions.UnusedSlot80.ToolsR.φ_AΔ (Formalism.MainNotions.UnusedSlot80.ArcC.lam_mem_AΔ W C.hR.1 A _ e)
  choose w hwΔ hfw using hfr0
  set aa' : Fin d → LetA O n := fun m => letE a' * (W.π₀ * U) * w m with haa'
  have haa'Δ : ∀ m, aa' m ∈ W.AΔ := fun m => W.AΔ.mul_mem (W.AΔ.mul_mem
    (Formalism.MainNotions.UnusedSlot80.SatPW.letE_mem_AΔ W a') (W.AΔ.mul_mem C.hR.1 hUΔ)) (hwΔ m)
  obtain ⟨κ₀, Hh, hHh⟩ := Formalism.MainNotions.UnusedSlot80.LevC.horTr_exists W C.hO2 C.hH C.hCA T hT.1 c' b sol hb (A.M PD.p)
  have hHΔ : ∀ j, Formalism.MainNotions.LiftingTheory.InNΔi W T c' (Hh j) := fun j =>
    Formalism.MainNotions.UnusedSlot80.LevE.hor_mem T c' b hb.1 sol C.hR.1 (A.M PD.p) κ₀ j (hHh j)
  obtain ⟨Pu, hPu⟩ := first_factor_power_isUnit_etale C.hR H
  set Pinv : W.EE := ((Pu⁻¹ : W.EEˣ) : W.EE) with hPinv
  have hPP : Pinv * algebraMap (LetA O n) W.EE (ps W 0 ^ H) = 1 := by rw [hPinv, ← hPu]; exact Units.inv_mul Pu
  set Y : W.DD T := ∑ j, aa' j • ((W.φD T) ^ (e + 1)) (Hh j) with hY
  set z : W.DD T := Pinv • Y with hz

  have hΛz : Λ' • z = U • Y := by
    rw [hz, ← algebraMap_smul W.EE Λ', smul_smul, hlam, map_mul, mul_comm (algebraMap _ _ (ps W 0 ^ H)),
      mul_assoc, mul_comm (algebraMap _ _ (ps W 0 ^ H)), hPP, mul_one, algebraMap_smul]
  have hzP : InFP W T c' (e + 1) 1 (Λ' • z) := by
    rw [hΛz, hY, Finset.smul_sum]
    refine ⟨_, AddSubgroup.sum_mem _ fun j _ => ?_, (one_smul _ _).symm⟩
    rw [smul_smul]
    exact Formalism.MainNotions.UnusedSlot80.Relay2.Pp_gen W T c' (e + 1) (W.AΔ.mul_mem hUΔ (haa'Δ j)) (hHΔ j)

  have hzrep : RepVV W T c' (e + 1) (A.M PD.p) Λ' b sol (lA W ^ 0 • z) (fun m => lE W κ₀ * f m) := by
    rw [Formalism.MainNotions.UnusedSlot80.LevC.repVV_iff]
    refine ⟨κ₀, Hh, hHh, 0, fun m => lA W ^ κ₀ * (U * aa' m), fun m =>
      ⟨W.AΔ.mul_mem (Formalism.MainNotions.UnusedSlot80.LevC.lA_mem W κ₀) (W.AΔ.mul_mem hUΔ (haa'Δ m)), ?_⟩, ?_⟩
    · rw [hlam, Formalism.MainNotions.UnusedSlot80.LevC.lE_eq, map_mul, map_mul, map_mul, ← hfw m]
      ring
    · have e0 : lA W ^ 0 • (lA W ^ κ₀ • Λ' • (lA W ^ 0 • z) -
          ∑ m, (lA W ^ κ₀ * (U * aa' m)) • ((W.φD T) ^ (e + 1)) (Hh m)) = 0 := by
        rw [pow_zero, one_smul, one_smul, hΛz, hY, Finset.smul_sum, Finset.smul_sum]
        simp only [smul_smul]
        exact sub_self _
      rw [e0]
      exact Formalism.MainNotions.UnusedSlot80.Relay2.inMultiple_zero W T c' (e + 1) _

  suffices hzN : InFNc W T a' 1 z from
    Formalism.MainNotions.UnusedSlot80.LevC.mem_of_sec_eq C A hA c' hc' T hT b sol hb (e + 1) x z k 0 κ₀ f hxP hzP hzN hrep hzrep

  have hYΔ : ∀ δ ∈ W.DelF, W.γD T δ Y = Y := by
    intro δ hδ
    rw [hY, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Formalism.MainNotions.UnusedSlot80.SatW.γD_smulA', haa'Δ j δ hδ, Formalism.MainNotions.UnusedSlot80.PhiPowers.φD_pow_Δ W T (hHΔ j).1.2 (e + 1) δ hδ]
  have hPz : ps W 0 ^ H • z = Y := by
    rw [hz, ← algebraMap_smul W.EE (ps W 0 ^ H), smul_smul, mul_comm, hPP, one_smul]
  have hzΔ : ∀ δ ∈ W.DelF, W.γD T δ z = z := by
    intro δ hδ
    refine Formalism.MainNotions.UnusedSlot80.SatW.smul_cancel W T (g := ps W 0 ^ H) ⟨Pu, hPu⟩ ?_
    rw [← (W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.PhiPowers.ps_mem_AΔ W C.hR.1 0) H) δ hδ, ← Formalism.MainNotions.UnusedSlot80.SatW.γD_smulA', hPz, hYΔ δ hδ,
      (W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.PhiPowers.ps_mem_AΔ W C.hR.1 0) H) δ hδ, hPz]
  have hYl : (letE a' : LetA O n) • Y = Y := by
    rw [hY, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, haa', ← mul_assoc, ← mul_assoc, Formalism.MainNotions.WachCoordinates.Br.letE_mul_self]
  have hzl : (letE a' : LetA O n) • z = z := by rw [hz, smul_comm, hYl]

  obtain ⟨w0, hw0, w0', hww0, -⟩ := Formalism.MainNotions.UnusedSlot80.LevC.q_unit W C.hR C.hp0
  have hZN : ∀ j, W.q ^ H • W.φD T (abelian₂ W A a e • ((W.φD T) ^ e) (Hh j)) ∈ W.N T := fun j =>
    qφ_mem C A hA c' hc' T hT e (Hh j) (hHΔ j)
  have hQ : W.Q = W.q := by simp [LocWach.Q, C.hs]
  have hdec : W.Q ^ (H + H) • z = ∑ j, (w0 ^ H * (letE a' * W.π₀ * w j)) •
      (W.q ^ H • W.φD T (abelian₂ W A a e • ((W.φD T) ^ e) (Hh j))) := by
    have e1 : W.Q ^ (H + H) • z = (W.q ^ H * w0 ^ H) • Y := by
      rw [hQ, hz, ← algebraMap_smul W.EE (W.q ^ (H + H)), smul_smul, ← algebraMap_smul W.EE (W.q ^ H * w0 ^ H)]
      congr 1
      rw [pow_add, hw0, mul_pow]
      simp only [map_mul]
      linear_combination (algebraMap (LetA O n) W.EE (w0 ^ H) * algebraMap (LetA O n) W.EE (ps W 0 ^ H) *
        algebraMap (LetA O n) W.EE (w0 ^ H)) * hPP
    rw [e1, hY, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [φD_smulA, ← Formalism.MainNotions.UnusedSlot80.PhiPowers.pow_apply_succ, smul_smul, smul_smul, smul_smul, haa']
    unfold Formalism.MainNotions.UnusedSlot80.LevC.LamUp at hUdef
    rw [hUdef]
    congr 1
    ring
  have hK : W.Q ^ (H + H) • z ∈ W.N T := by
    rw [hdec]; exact (W.N T).sum_mem fun j _ => (W.N T).smul_mem _ (hZN j)

  obtain ⟨I, g, c₀, α, hg, hF⟩ := hS
  choose u hu hgu using fun i => (hg i).1
  set den : Fin I → LetA O n := fun i => ∏ s ∈ Finset.range (e + 1), ps W s ^ (-(α i s)).toNat with hden
  set num : Fin I → LetA O n := fun i => ∏ s ∈ Finset.range (e + 1), ps W s ^ (α i s).toNat with hnum
  set DEN : LetA O n := ∏ i, den i with hDEN
  set DENx : Fin I → LetA O n := fun i => ∏ i' ∈ Finset.univ.erase i, den i' with hDENx
  have hDENi : ∀ i, DEN = den i * DENx i := fun i => (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  set Nn : Fin I → LetA O n := fun i => letE a' * num i * u i * DENx i with hNn
  have hLetA : ∀ m, DEN * lA W ^ κ * aa' m = ps W 0 ^ H * ∑ i, Nn i * algebraMap O (LetA O n) (c₀ i m) := by
    intro m
    apply W.EE_inj
    have h1 := hF m
    simp only at h1
    have hfw' : algebraMap (LetA O n) W.EE (aa' m) = algebraMap (LetA O n) W.EE (ps W 0 ^ H) * f m :=
      (hfw m).symm
    have h2 : algebraMap (LetA O n) W.EE (DEN * lA W ^ κ * aa' m) =
        algebraMap (LetA O n) W.EE (DEN * ps W 0 ^ H) * (lE W κ * f m) := by
      rw [map_mul (algebraMap (LetA O n) W.EE) (DEN * lA W ^ κ) (aa' m), hfw', Formalism.MainNotions.UnusedSlot80.LevC.lE_eq,
        map_mul, map_mul]
      ring
    rw [h2, h1, map_mul (algebraMap (LetA O n) W.EE) (ps W 0 ^ H), map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hgi := hgu i
    rw [hDENi i, IsScalarTower.algebraMap_apply O (LetA O n) W.EE (c₀ i m)]
    calc algebraMap (LetA O n) W.EE (den i * DENx i * ps W 0 ^ H) *
          (g i * algebraMap (LetA O n) W.EE (algebraMap O (LetA O n) (c₀ i m)))
        = algebraMap (LetA O n) W.EE (ps W 0 ^ H) * algebraMap (LetA O n) W.EE (DENx i) *
          (algebraMap (LetA O n) W.EE (den i) * g i) *
            algebraMap (LetA O n) W.EE (algebraMap O (LetA O n) (c₀ i m)) := by
          simp only [map_mul]; ring
      _ = _ := by
        rw [hgi]
        simp only [hNn, map_mul]
        ring

  have hpL : (PD.p : LL) ≠ 0 := Formalism.MainNotions.UnusedSlot80.ArcF.p_ne_zero W
  have hLetA' : ∀ j, DEN * lA W ^ κ * ((w0 ^ H * (letE a' * W.π₀ * w j)) * (W.q ^ H * W.φA (abelian₂ W A a e))) =
      W.q ^ (H + H) * ∑ i, Nn i * algebraMap O (LetA O n) (c₀ i j) := by
    intro j
    have h := hLetA j
    simp only [haa'] at h
    have hU' : W.φA (abelian₂ W A a e) = U := by rw [hUdef]; rfl
    rw [hU', pow_add, hw0, mul_pow]
    linear_combination (w0 ^ H * w0 ^ H * ps W 0 ^ H) * h
  have hexp : ∀ ζ : LL, IsPrimitiveRoot ζ PD.p → ∀ j' : ℤ,
      W.levN T a' ζ ⟨W.Q ^ (H + H) • z, hK⟩ j' ∈ Formalism.MainNotions.WachCoordinates.FilLev W T a' 0 (((H + H : ℕ) : ℤ) - j') := by
    intro ζ hζ j'
    set Fil' : ℤ → Submodule LL (T.V ⊗[Qp] B) := fun u =>
      (Formalism.MainNotions.WachCoordinates.FilLev W T a' 0 u).comap (ιV PD (LL := LL) (V := T.V)) with hFil'
    have hFa : Antitone Fil' := fun u u' h => Submodule.comap_mono (Formalism.MainNotions.UnusedSlot80.LevR.filLev_anti W T a' 0 h)
    rw [Ti.hEq]
    show levB T a' ζ ⟨W.Q ^ (H + H) • z, hK⟩ j' ∈ Fil' (((H + H : ℕ) : ℤ) - j')

    set cj : Fin d → LetA O n := fun j => w0 ^ H * (letE a' * W.π₀ * w j) with hcj
    have hsub : (⟨W.Q ^ (H + H) • z, hK⟩ : ↥(W.N T)) =
        ∑ j, cj j • (⟨_, hZN j⟩ : ↥(W.N T)) := Subtype.ext (by
          rw [Submodule.coe_sum]
          simp only [Submodule.coe_smul]
          exact hdec)
    have hdecB : levB T a' ζ ⟨W.Q ^ (H + H) • z, hK⟩ j' =
        ∑ j, smulS (W.lev a' ζ (cj j)) (levB T a' ζ ⟨_, hZN j⟩) j' := by
      rw [hsub, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [Formalism.MainNotions.UnusedSlot80.LevE.levB_smul W levB Ti.hEq Ti.hsupp]
    rw [hdecB]
    set N₀ : ℤ := (((PD.p - 1) * A.M PD.p : ℕ) : ℤ) + H with hN₀
    by_cases hlo : j' < N₀
    ·
      set vv : Fin d → T.V ⊗[Qp] B := fun j => ((PD.p : LL) ^ κ₀) •
        ((Formalism.WeaklyAdmissibleFiltrations.φVB PD (LL := LL) (V := T.V)) ^ (e + 1)) (cmpD W T (b j)) with hvv
      set g₁ : PowerSeries LL := W.lev a' ζ (W.q ^ H * W.φA (abelian₂ W A a e)) with hg₁
      have hagree : ∀ j, smulS (W.lev a' ζ (cj j)) (levB T a' ζ ⟨_, hZN j⟩) j' =
          smulS (W.lev a' ζ (cj j * (W.q ^ H * W.φA (abelian₂ W A a e)))) (fun k : ℤ => if k = 0 then vv j else 0) j' := by
        intro j
        obtain ⟨mj, hmj⟩ := Ti.hsupp T a' ζ ⟨_, hZN j⟩
        have hEF := Formalism.MainNotions.UnusedSlot80.LevE.expFrame0_of Ti C.hs C.hR C.hp0 C.h5 C.hH C.hCA A hA c' hc' T hT b sol hb
          e ζ hζ (A.M PD.p) κ₀ j (Hh j) (hHh j) H (hZN j)
        have h1 := Formalism.MainNotions.UnusedSlot80.LevE.smulS_congr_lt (LB_mono (fun k hk => hmj k hk) (min_le_left mj 0))
          (LB_mono (LB_smulS (LB_delta (vv j)) g₁) (min_le_right mj 0)) (W.lev a' ζ (cj j)) N₀ hEF j' hlo
        rw [h1, ← smulS_mul (LB_delta (vv j)), ← map_mul]
      rw [Finset.sum_congr rfl fun j _ => hagree j]

      obtain ⟨uD, huD, huDc⟩ : ∃ uD : PowerSeries LL, W.lev a' ζ DEN =
          PowerSeries.X ^ (∑ i, (-(α i 0)).toNat) * uD ∧ PowerSeries.constantCoeff uD ≠ 0 := by
        choose ui hui huic using fun i => lev_prod_ps Ti C.hR C.hp0 a' ζ hζ (fun s => (-(α i s)).toNat) (e + 1)
        refine ⟨∏ i, ui i, ?_, ?_⟩
        · rw [hDEN, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by rw [hui i]; simp
        · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => huic i
      have hl : W.lev a' ζ (lA W) = PowerSeries.C (PD.p : LL) := by
        unfold lA; rw [map_natCast, map_natCast]
      have hid : ∀ j, PowerSeries.C ((PD.p : LL) ^ κ) * (PowerSeries.X ^ (∑ i, (-(α i 0)).toNat) * uD) *
          W.lev a' ζ (cj j * (W.q ^ H * W.φA (abelian₂ W A a e))) =
          ∑ i, PowerSeries.C (algebraMap O LL (c₀ i j)) * W.lev a' ζ (W.q ^ (H + H) * Nn i) := by
        intro j
        rw [← huD]
        have h := congrArg (W.lev a' ζ) (hLetA' j)
        simp only [map_mul, map_pow, map_sum, hl] at h
        have h' : ∑ i, PowerSeries.C (algebraMap O LL (c₀ i j)) * W.lev a' ζ (W.q ^ (H + H) * Nn i) =
            W.lev a' ζ (W.q ^ (H + H)) * ∑ i, W.lev a' ζ (Nn i * algebraMap O (LetA O n) (c₀ i j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul (W.lev a' ζ) (W.q ^ (H + H)) (Nn i), map_mul (W.lev a' ζ) (Nn i),
            AlgHom.commutes, PowerSeries.algebraMap_apply]
          ring
        rw [h']
        simp only [hcj, map_mul, map_pow, map_sum]
        linear_combination h
      have hdg := dg_core hFa (fun j => W.lev a' ζ (cj j * (W.q ^ H * W.φA (abelian₂ W A a e)))) vv
        (fun i j => algebraMap O LL (c₀ i j)) (fun i => W.lev a' ζ (W.q ^ (H + H) * Nn i)) (fun i => α i 0)
        (∑ i, (-(α i 0)).toNat) uD huDc ((PD.p : LL) ^ κ) (pow_ne_zero _ hpL) (((H + H : ℕ) : ℤ)) hid
        (fun i => 2 * H + (α i 0).toNat + ∑ i' ∈ Finset.univ.erase i, (-(α i' 0)).toNat)
        (fun i => by
          have h1 : (∑ x, (((-(α x 0)).toNat : ℕ) : ℤ)) = (((-(α i 0)).toNat : ℕ) : ℤ) +
              ∑ x ∈ Finset.univ.erase i, (((-(α x 0)).toNat : ℕ) : ℤ) :=
            (Finset.add_sum_erase Finset.univ (fun x => (((-(α x 0)).toNat : ℕ) : ℤ)) (Finset.mem_univ i)).symm
          have h2 := Int.toNat_sub_toNat_neg (α i 0)
          push_cast
          rw [h1]
          omega)
        (fun i => by
          obtain ⟨u₀, hu₀, -⟩ := Formalism.MainNotions.N.Pv.LocalLengthBound.lev_q_simple W a' ζ hζ
          obtain ⟨un, hun, -⟩ := lev_prod_ps Ti C.hR C.hp0 a' ζ hζ (fun s => (α i s).toNat) (e + 1)
          have hq : (PowerSeries.X : PowerSeries LL) ^ (H + H) ∣ W.lev a' ζ (W.q ^ (H + H)) := by
            rw [map_pow, hu₀, mul_pow]; exact Dvd.intro _ rfl
          have hnu : (PowerSeries.X : PowerSeries LL) ^ (α i 0).toNat ∣ W.lev a' ζ (num i) := by
            rw [hnum]; simp only at hun ⊢; rw [hun]
            simp only [Nat.add_one_ne_zero, if_false]; exact Dvd.intro _ rfl
          have hde : (PowerSeries.X : PowerSeries LL) ^ (∑ i' ∈ Finset.univ.erase i, (-(α i' 0)).toNat) ∣
              W.lev a' ζ (DENx i) := by
            rw [hDENx]
            simp only
            rw [map_prod, ← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_dvd_prod_of_dvd _ _ fun i' _ => ?_
            obtain ⟨ud, hud, -⟩ := lev_prod_ps Ti C.hR C.hp0 a' ζ hζ (fun s => (-(α i' s)).toNat) (e + 1)
            rw [hden]; simp only at hud ⊢; rw [hud]
            simp only [Nat.add_one_ne_zero, if_false]; exact Dvd.intro _ rfl
          have h3 := mul_dvd_mul hq (mul_dvd_mul hnu hde)
          rw [← pow_add, ← pow_add] at h3
          rw [show 2 * H + (α i 0).toNat + ∑ i' ∈ Finset.univ.erase i, (-(α i' 0)).toNat =
            H + H + ((α i 0).toNat + ∑ i' ∈ Finset.univ.erase i, (-(α i' 0)).toNat) by ring]
          refine h3.trans (Dvd.intro (W.lev a' ζ (letE a') * W.lev a' ζ (u i)) ?_)
          rw [hNn]
          simp only [map_mul]
          ring)
        (fun i => by
          have hcond := (hg i).2 0 (by omega)
          show ιV PD (LL := LL) (V := T.V) (∑ j, algebraMap O LL (c₀ i j) • vv j) ∈
            Formalism.MainNotions.WachCoordinates.FilLev W T a' 0 (-(α i 0))
          have e1 : ∑ j, algebraMap O LL (c₀ i j) • vv j = ((PD.p : LL) ^ κ₀) • dvO W T (e + 1) b (c₀ i) := by
            unfold dvO dv
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hvv]; simp only; rw [smul_comm]
          rw [e1, map_smul]
          exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hcond))
      exact hdg j'
    ·
      rw [← hdecB]
      have hD := hmem T a' ζ ⟨_, hK⟩ j'
      obtain ⟨τ, hτ, hover⟩ := Formalism.MainNotions.UnusedSlot80.LevC.tau_over W C.hbij a'
      set Mw' : ℕ := Formalism.MainNotions.UnusedSlot80.PhiPowers.Mw A.G₀ A.S A.η (A.ty a') with hMw'
      have hJ : ∀ u, IsJumpV PD T.ρ τ u → -(Mw' : ℤ) ≤ u := fun u hu =>
        (Formalism.MainNotions.UnusedSlot80.PhiPowers.win_sub A.G₀ A.S A.η (A.ty a') (hA.2.2.2.2.1 a') (hT.2 a' τ hτ u hu)).1
      have hlow := Formalism.MainNotions.UnusedSlot80.LevC.fil_low W T a' τ hover C.hbij.2 Mw' hJ hD
      have hMH : Mw' ≤ H := by
        have := Formalism.MainNotions.UnusedSlot80.ArcC.hs_ge A hA c' hc' (e + 1) (e + 1) (by omega) le_rfl
        rwa [Nat.sub_self] at this
      have hHh : H ≤ A.h := Formalism.MainNotions.UnusedSlot80.ArcC.hs_le_h A hA a' (e + 1) 0
      have hlt := Formalism.MainNotions.UnusedSlot80.ArcC.two_h_lt A C.h5p
      have hle : ((H + H : ℕ) : ℤ) - j' ≤ -(Mw' : ℤ) := by
        have : (N₀ : ℤ) ≤ j' := by omega
        rw [hN₀] at this
        push_cast at this ⊢
        nlinarith
      have hF := Formalism.MainNotions.UnusedSlot80.LevR.filCris_anti T.ρ hle hlow
      show ιV PD (LL := LL) (V := T.V) (levB T a' ζ ⟨_, hK⟩ j') ∈ Formalism.MainNotions.WachCoordinates.FilLev W T a' 0 _
      refine Submodule.mem_map_of_mem (Submodule.mem_map.2 ⟨levB T a' ζ ⟨_, hK⟩ j', ⟨hF, ?_⟩, by simp⟩)
      simpa using hD
  have hz' : z ∈ W.N T := hMC T hT.1 a' z (H + H) hK hzl hexp
  exact ⟨z, ⟨hz', hzΔ⟩, hzl, (one_smul _ _).symm⟩
end Formalism.MainNotions.UnusedSlot80.LevM

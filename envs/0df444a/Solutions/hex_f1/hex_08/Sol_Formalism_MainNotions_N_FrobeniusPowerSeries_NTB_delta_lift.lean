-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.NTB.delta_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:47:35.117155+00:00
-- url     : https://prove2.me/submissions/3a988d43-14d9-480a-a4b4-6c4831662e78

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_43.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCrystalline
import Theorems.hex_13.hex_cd.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_delF_mul
import Theorems.hex_95.hex_15.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_delF_inv
import Theorems.hex_89.hex_cd.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__A_letE_ac3cad67f4b3
import Theorems.hex_a3.hex_70.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__D_smulA_0f1d6466d1e9
import Theorems.hex_01.hex_55.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_map_smulA
import Theorems.hex_fb.hex_92.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_letE_idem
import Theorems.hex_cd.hex_b0.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB_p9mod_of
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4e.hex_1b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_delF_inv
import Theorems.hex_df.hex_24.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_delF_mul
import Theorems.hex_b9.hex_02.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_map_smulA
import Theorems.hex_d0.hex_e8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesD_letE_idem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_34.hex_cd.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_letE_a31227fbc73d
import Theorems.hex_85.hex_2b.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__D_smulA_d71d56fe7302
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
theorem _root_.solution (hcase : Formalism.MainNotions.LiftingTheory.CaseA W) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L) (hT₁ : IsCrys PD T₁.ρ) (hΔ : IsUnit (((PD.p - 1 : ℕ) : O)))
    (c : ZMod n) (rr : ℕ) (hrr : Formalism.MainNotions.LiftingTheory.KillsΔ W F c (Formalism.MainNotions.LiftingTheory.lp W rr))
    {y : W.DD T₂} (hy : y ∈ W.NΔ T₂) (hyc : (letE (O := O) c : LetA O n) • y = y) :
    ∃ x ∈ W.NΔ T₁, (letE (O := O) c : LetA O n) • x = x ∧ W.map F x = Formalism.MainNotions.LiftingTheory.lp W rr • y := by
  have hyl : y ∈ W.Nl T₂ c := ⟨y, hy.1, by
    show ((letE (O := O) c : LetA O n) • LinearMap.id) y = y
    rw [LinearMap.smul_apply, LinearMap.id_apply, hyc]⟩
  obtain ⟨x, hx, hxe⟩ := hrr y hyl hy.2
  obtain ⟨m, hm, hmx⟩ := hx
  have hxe' : W.map F x = Formalism.MainNotions.LiftingTheory.lp W rr • y := hxe
  have hx0 : x = (letE (O := O) c : LetA O n) • m := by rw [← hmx]; rfl
  have hxN : x ∈ W.N T₁ := by rw [hx0]; exact (W.N T₁).smul_mem _ hm
  have hxc : (letE (O := O) c : LetA O n) • x = x := by rw [hx0, smul_smul, letE_idem]
  have hFx : W.map F x = Formalism.MainNotions.LiftingTheory.lp W rr • y := hxe'
  set avg : W.DD T₁ := ∑ δ ∈ W.DelF, W.γD T₁ δ x with havg
  have havgN : avg ∈ W.N T₁ := Submodule.sum_mem _ fun δ _ => W.N_Γ T₁ δ x hxN
  have havgΔ : ∀ δ ∈ W.DelF, W.γD T₁ δ avg = avg := by
    intro δ hδ
    rw [havg, map_sum]
    refine Finset.sum_nbij' (δ * ·) (δ⁻¹ * ·) (fun g hg => delF_mul W hδ hg)
      (fun g hg => delF_mul W (delF_inv W hδ) hg) (fun g _ => by simp) (fun g _ => by simp)
      (fun g _ => ?_)
    rw [W.γD_mul]
  have havgc : (letE (O := O) c : LetA O n) • avg = avg := by
    rw [havg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [← γA_letE W δ c, ← γD_smulA, hxc]
  have hFavg : W.map F avg = ((PD.p - 1 : ℕ) : O) • (Formalism.MainNotions.LiftingTheory.lp W rr • y) := by
    rw [havg, map_sum]
    have : ∀ δ ∈ W.DelF, W.map F (W.γD T₁ δ x) = Formalism.MainNotions.LiftingTheory.lp W rr • y := by
      intro δ hδ
      rw [W.map_γ, hFx, γD_smulA, hy.2 δ hδ]
      congr 1
      simp [Formalism.MainNotions.LiftingTheory.lp, map_pow, map_natCast]
    rw [Finset.sum_congr rfl this, Finset.sum_const, (p9mod_of W hcase hP9 T₁ hT₁).1,
      Nat.cast_smul_eq_nsmul]
  refine ⟨((hΔ.unit⁻¹ : Oˣ) : O) • avg, (W.NΔ T₁).smul_mem _ ⟨havgN, havgΔ⟩, ?_, ?_⟩
  · rw [smul_comm, havgc]
  · rw [← algebraMap_smul (LetA O n), map_smulA, algebraMap_smul, hFavg, smul_smul,
      IsUnit.val_inv_mul, one_smul]
end Formalism.MainNotions.N.FrobeniusPowerSeries.NTB

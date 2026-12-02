-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthTwoLifting_lift__788f5e9ea772
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:11:19.344724+00:00
-- url     : https://prove2.me/submissions/f2b461b5-daa6-4495-8ee9-2365d7054af5

import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_e5.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AcoordSumVecMul
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_4f.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_PhiSqPi0PowEqPi0LambdaSq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4e.hex_1b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_delF_inv
import Theorems.hex_df.hex_24.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_delF_mul
import Theorems.hex_79.hex_4c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_TypesA_lA_pow_smul
import Theorems.hex_50.hex_43.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_lemG_units
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1a.hex_55.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_unit
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_8f.hex_78.Thm_P2M_Formalism_MainNotions_ArcLiftingSetup__A_letE_d51e2b292398
import Theorems.hex_34.hex_cd.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_letE_a31227fbc73d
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwoLifting
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwoLifting
theorem _root_.solution [FiniteDimensional Qp LL] (W : LocWach PD LL O v n) (hcase : Formalism.MainNotions.LiftingTheory.CaseA W)
    (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hO : ∀ x : O, 0 ≤ v (algebraMap O LL x))
    (hOv : ∀ x : LL, 0 ≤ v x → ∃ y : O, algebraMap O LL y = x) (hinj : Function.Injective (algebraMap O LL))
    {T₁ T₂ : LocLat G Qp LL O} (hT₁ : IsCrys PD T₁.ρ) (F : LatHom T₁.L T₂.L) (c : ZMod n) (rr : ℕ)
    (hk : Formalism.MainNotions.LiftingTheory.KillsΔ W F c (Formalism.MainNotions.LiftingTheory.lp W rr)) (n₂ : W.DD T₂) (hn₂ : InFNc W T₂ c 1 n₂) :
    ∃ n₁, InFNc W T₁ c 1 n₁ ∧ W.map F n₁ = lA W ^ rr • n₂ := by
  classical
  obtain ⟨y₂, hy₂, hy₂c, rfl⟩ := hn₂
  rw [one_smul]
  have hy₂' : y₂ ∈ W.N T₂ ∧ ∀ δ ∈ W.DelF, W.γD T₂ δ y₂ = y₂ := hy₂
  have hNl : y₂ ∈ W.Nl T₂ c :=
    Submodule.mem_map.2 ⟨y₂, hy₂'.1, by rw [LinearMap.smul_apply, LinearMap.id_apply, hy₂c]⟩
  obtain ⟨x₁, hx₁, hx₁F⟩ := Submodule.mem_map.1 (hk y₂ hNl hy₂'.2)
  obtain ⟨z₁, hz₁N, hz₁⟩ := Submodule.mem_map.1 hx₁
  rw [LinearMap.smul_apply, LinearMap.id_apply] at hz₁
  have hx₁N : x₁ ∈ W.N T₁ := by rw [← hz₁]; exact (W.N T₁).smul_mem _ hz₁N
  have hx₁c : (letE c : LetA O n) • x₁ = x₁ := by
    rw [← hz₁, smul_smul, Formalism.MainNotions.WachCoordinates.Br.letE_mul_self]
  have hx₁F' : W.map F x₁ = lA W ^ rr • y₂ := hx₁F
  obtain ⟨-, -, hU⟩ := lemG_units W hcase hP9 hT₁ hO hOv hinj
  set u : Oˣ := hU.unit with hu
  have hγl : ∀ (δ : W.Gam) (x : W.DD T₁),
      W.γD T₁ δ ((letE c : LetA O n) • x) = (letE c : LetA O n) • W.γD T₁ δ x := by
    intro δ x
    rw [← algebraMap_smul W.EE (letE c : LetA O n) x, W.γD_smul, W.γE_ext, algebraMap_smul]
    congr 1
    exact GS.γA_letE W δ c
  set n₁ : W.DD T₁ := ((u⁻¹ : Oˣ) : O) • ∑ δ ∈ W.DelF, W.γD T₁ δ x₁ with hn₁
  refine ⟨n₁, ⟨n₁, ?_, ?_, (one_smul _ _).symm⟩, ?_⟩
  · show n₁ ∈ W.N T₁ ∧ ∀ δ ∈ W.DelF, W.γD T₁ δ n₁ = n₁
    refine ⟨?_, fun δ' hδ' => ?_⟩
    · rw [hn₁, ← algebraMap_smul (LetA O n)]
      exact (W.N T₁).smul_mem _ ((W.N T₁).sum_mem fun δ _ => W.N_Γ T₁ δ x₁ hx₁N)
    · rw [hn₁, map_smul, map_sum]
      congr 1
      refine Finset.sum_nbij' (δ' * ·) (δ'⁻¹ * ·) (fun g hg => TypesA.delF_mul W hδ' hg)
        (fun g hg => TypesA.delF_mul W (TypesA.delF_inv W hδ') hg) (fun g _ => by simp)
        (fun g _ => by simp) (fun g _ => ?_)
      rw [W.γD_mul]
  · rw [hn₁, smul_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [← hγl, hx₁c]
  · have hγ₂ : ∀ δ ∈ W.DelF, W.γD T₂ δ (W.map F x₁) = lA W ^ rr • y₂ := by
      intro δ hδ
      rw [hx₁F', TypesA.lA_pow_smul, map_nsmul, hy₂'.2 δ hδ]
    rw [hn₁, ← algebraMap_smul W.EE, map_smul, map_sum]
    simp only [W.map_γ]
    rw [Finset.sum_congr rfl hγ₂, Finset.sum_const, algebraMap_smul, ← Nat.cast_smul_eq_nsmul O, smul_smul]
    have : ((u⁻¹ : Oˣ) : O) * (W.DelF.card : O) = 1 := by
      rw [hu]
      exact hU.val_inv_mul
    rw [this, one_smul]
end Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthTwoLifting

-- Prove2me | solution 1 for GlobalTheory.TwistJump.finrank_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:02:11.654716+00:00
-- url     : https://prove2.me/submissions/3efbea16-301e-4cda-8ded-c56772199aed

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_98.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFilteredStatement
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_9b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LineOfSingleJump
import Theorems.hex_b3.hex_f9.Thm_GlobalTheory_TwistJump_mem_fildR
import Theorems.hex_ef.hex_52.Thm_GlobalTheory_TwistJump_actVdR_act
import Theorems.hex_59.hex_18.Thm_GlobalTheory_TwistJump_actVdR_twist
import Theorems.hex_90.hex_75.Thm_GlobalTheory_TwistJump_actVdR_char
import Theorems.hex_e5.hex_92.Thm_GlobalTheory_TwistJump_map_mulLeft
import Theorems.hex_a5.hex_2d.Thm_GlobalTheory_TwistJump_mul_mem_filV
import Theorems.hex_e2.hex_79.Thm_GlobalTheory_TwistJump_exists_idem
import Theorems.hex_1e.hex_fe.Thm_GlobalTheory_TwistJump_line_of_single_jump
import Theorems.hex_a7.hex_13.Thm_GlobalTheory_TwistJump_act_maps
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_df.hex_67.Thm_GlobalTheory_Cmp_SmallJumps_filV_anti
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwistJump
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {A : Type} [CommRing A] [Algebra Qp A] [Algebra LL A] [IsScalarTower Qp LL A]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace GlobalTheory.TwistJump
theorem _root_.solution [Algebra.IsSeparable Qp K] (ε : A →ₐ[LL] LL)
    (ρ ρ' : Representation LL G V) (ν : Representation LL G A) (χ : G → LL)
    (hν : ∀ g x, ν g x = χ g • x) (hρ : ∀ g x, ρ' g x = χ g • ρ g x)
    {m : ℕ} (k : Fin m → ℤ) (β : Fin m → BdR) (d : Fin m → A ⊗[Qp] BdR)
    (hd : ∀ i, d i ∈ DdR PD ν ∧ d i ∈ FilV PD (LL := LL) (V := A) (k i) ∧ β i ∈ PD.Fil (0 - k i))
    (h1 : (1 : A ⊗[Qp] BdR) =
      ∑ i, AlgebraTensorModule.map (LinearMap.id : A →ₗ[LL] A) (LinearMap.mulLeft Qp (β i)) (d i))
    (τ : K →ₐ[Qp] LL) (b : ℤ) (h : ∀ a : ℤ, multV PD ν τ a = if a = b then 1 else 0) (a : ℤ) :
    finrank LL (FildR PD ρ' τ (a + b)) = finrank LL (FildR PD ρ τ a) := by
  obtain ⟨u, hu0, hug, huc, hu1⟩ := exists_idem PD (V := V) ε τ
  obtain ⟨p, hp, hline⟩ := line_of_single_jump PD ν τ b h
  have hχ : ∀ g, χ g ≠ 0 := fun g h0 => by
    have := congrArg ε (ν.self_inv_apply g 1)
    rw [hν, h0, zero_smul, map_zero, map_one] at this
    exact zero_ne_one this
  have hud : ∀ i, u * d i ∈ FildR PD ν τ (k i) := fun i => by
    rw [mem_fildR]
    refine ⟨⟨fun g => ?_, fun c => ?_⟩, by simpa using mul_mem_filV PD hu0 (hd i).2.1⟩
    · have := (hd i).1
      simp only [DdR, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.id_apply, sub_eq_zero] at this
      have h2 := this g
      rw [actVdR_char PD ν g _ (hν g)] at h2 ⊢
      rw [map_mul, hug, ← mul_smul_comm, h2]
    · rw [mulVdR, map_mulLeft, ← mul_assoc, huc, smul_mul_assoc]
  choose c hc hc0 using fun i => hline _ _ (hud i)
  let s : A ⊗[Qp] BdR := ∑ i, c i • ((1 : A) ⊗ₜ β i)
  have hs : s ∈ FilV PD (LL := LL) (V := A) (-b) := by
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases le_or_gt (k i) b with hk | hk
    · refine Submodule.smul_mem _ _ (GlobalTheory.Cmp.SmallJumps.filV_anti PD (by omega : -b ≤ 0 - k i) ?_)
      exact ⟨1 ⊗ₜ ⟨β i, (hd i).2.2⟩, rfl⟩
    · rw [hc0 i hk, zero_smul]
      exact Submodule.zero_mem _
  have hsp : s * p = u := by
    rw [← mul_one u, h1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mulLeft, mul_left_comm, hc, smul_mul_assoc, mul_smul_comm]
  rw [mem_fildR] at hp
  have hpg : ∀ g, χ g • gal PD (LL := LL) g p = p := fun g => by
    rw [← actVdR_char PD ν g _ (hν g), hp.1.1]
  have hsg : ∀ g, gal PD (LL := LL) g (u * s) = χ g • (u * s) := fun g => by
    have h2 := congrArg (gal PD (LL := LL) g) hsp
    rw [map_mul, hug] at h2
    rw [map_mul, hug]
    calc u * gal PD (LL := LL) g s = s * (χ g • gal PD (LL := LL) g p) * gal PD (LL := LL) g s := by
          rw [hpg, hsp]
      _ = χ g • (gal PD (LL := LL) g s * gal PD (LL := LL) g p * s) := by
          rw [mul_smul_comm, smul_mul_assoc]; congr 1; ring
      _ = _ := by rw [h2]
  have f1 := act_maps PD ε ρ ρ' τ (a := a) hp.2 fun g y hy => by
    rw [actVdR_twist PD ρ ρ' g _ (hρ g), actVdR_act, hy, ← LinearMap.smul_apply, ← map_smul, hpg]
  have f2 := act_maps PD ε ρ' ρ τ (a := a + b) (mul_mem_filV PD hu0 hs) fun g y hy => by
    rw [actVdR_twist PD ρ ρ' g _ (hρ g)] at hy
    rw [actVdR_act, hsg, map_smul, LinearMap.smul_apply, ← map_smul, hy]
  rw [show a + b + (-b + 0) = a by ring] at f2
  have hinv : ∀ y : V ⊗[Qp] BdR, (∀ c : K, mulVdR (LL := LL) c y = τ c • y) →
      act V ε (p * (u * s)) y = y := fun y hy => by
    rw [show p * (u * s) = u * (s * p) by ring, hsp, map_mul, Module.End.mul_apply, hu1 y hy, hu1 y hy]
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinear ((act V ε (u * s)).restrict f2)
    ((act V ε p).restrict f1) ?_ ?_)
  · ext y
    have := hinv y ((mem_fildR PD ρ τ _ _).1 y.2).1.2
    rwa [mul_comm, map_mul] at this
  · ext y
    have := hinv y ((mem_fildR PD ρ' τ _ _).1 y.2).1.2
    rwa [map_mul] at this
end GlobalTheory.TwistJump

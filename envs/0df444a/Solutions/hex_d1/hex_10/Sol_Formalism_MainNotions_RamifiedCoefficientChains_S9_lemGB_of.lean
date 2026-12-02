-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.lemGB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:42:55.353074+00:00
-- url     : https://prove2.me/submissions/5afc8b27-f97d-444d-bb6d-4f2f8da2a084

import Definitions.hex_6e.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInvariantPreimageAverage
import Definitions.hex_f1.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DerivativeProdSubEval
import Theorems.hex_00.hex_27.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_derivative_prod_sub_eval
import Theorems.hex_ec.hex_6a.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_addValuation_prod
import Theorems.hex_f1.hex_57.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_valuation_cc_sub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5f.hex_f8.Thm_Formalism_KernelCokernelLengths_RowDegreeJointLemmas_aR_nonneg
import Theorems.hex_2a.hex_6e.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_exists_mem_map_eq_smul
import Theorems.hex_54.hex_c5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_linearMap_aeval_apply_comm_of_intertwine
import Theorems.hex_e2.hex_e9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_FactorialSumBounds_sum_erase_add_sum_le
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_9e.hex_12.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_derivation_preserves_invariants
import Theorems.hex_cf.hex_11.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_exists_derivation_gamma_sub
import Theorems.hex_bc.hex_2c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_exists_invariant_preimage_average
import Theorems.hex_d5.hex_f7.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_gammaA_q_of_mem_delta
import Theorems.hex_92.hex_a7.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_gammaD_smul_letA
import Theorems.hex_72.hex_2c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_idempotent_smul_of_mem_letter
import Theorems.hex_67.hex_56.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_isUnit_q_of_uniformizer_unit
import Theorems.hex_aa.hex_0b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_map_comm_derivation
import Theorems.hex_db.hex_47.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_map_letA_smul_comm
import Theorems.hex_8e.hex_2b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_mem_letter_of_idempotent_smul
import Theorems.hex_23.hex_98.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_uniformizer_unit_and_delta_card
import Theorems.hex_db.hex_a5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_aR_nonneg
import Theorems.hex_dd.hex_21.Thm_Formalism_MainNotions_RamifiedCoefficientChains_one_le_lam
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Polynomial
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n) (hQ : Formalism.MainNotions.CrystallineLiftingInputs.QTool W)
    (hRN : Formalism.MainNotions.LiftingTheory.CaseA W → Formalism.MainNotions.CrystallineLiftingInputs.RToolNum W) (hC4 : Formalism.MainNotions.N.LetterConditionLocal W)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W) (hL : Formalism.MainNotions.LiftingTheory.coreL W)
    (hcc : Formalism.MainNotions.LiftingTheory.CaseA W → ∃ cc : ℤ → O,
      ∀ x : ℤ, (-((PD.p : ℕ) : O)) * cc x = (((W.χΓ W.gam) ^ (-x) : Oˣ) : O) - 1)
    (hΔ : Formalism.MainNotions.LiftingTheory.CaseA W → IsUnit ((PD.p - 1 : ℕ) : O)) (h56 : WachGammaDerivation W) : LemGB W := by
  intro d T₁ T₂ F b S η m hS i hi
  have hA : Formalism.MainNotions.LiftingTheory.CaseA W := hS.1
  have hl : 11 ≤ PD.p := hS.2.1
  have hsur : Formalism.MainNotions.LiftingTheory.Sur W F := hS.2.2.2.2.2.1
  have hjump := hS.2.2.2.2.2.2.1
  have hbR := hS.2.2.2.2.2.2.2.2.1 i
  have : Fact PD.p.Prime := ⟨PD.hp⟩
  have hRN := hRN hA
  obtain ⟨cc, hcc⟩ := hcc hA
  obtain ⟨hπ, hπΔ, hmod₁, hcard⟩ := uniformizer_unit_and_delta_card W h9 hA hsur.1
  have hΔ : IsUnit ((W.DelF.card : ℕ) : O) := by rw [hcard]; exact hΔ hA
  have hq := isUnit_q_of_uniformizer_unit W hπ
  obtain ⟨dop₁, hd₁⟩ := exists_derivation_gamma_sub W T₁ hπ
  obtain ⟨dop₂, hd₂⟩ := exists_derivation_gamma_sub W T₂ hπ
  have hl2 : 2 ≤ PD.p := by omega
  have hpR : (11 : ℝ) ≤ PD.p := by exact_mod_cast hl
  have haR0 : 0 ≤ aR PD.p (hpar n b S + η) := aR_nonneg PD.p _ hl2
  have haR3 : (3 : ℝ) ≤ aR PD.p (hpar n b S + η) := by
    have h1 := one_le_lam PD.p (hpar n b S + η) hl2
    have h2 : 0 ≤ (((hpar n b S + η : ℕ) : ℝ)) * (2 * (PD.p : ℝ) - 1) / ((PD.p : ℝ) - 1) ^ 2 :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (sq_nonneg _)
    unfold aR
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = ⌈aR PD.p (hpar n b S + η)⌉₊ := ⟨_, rfl⟩
  have halt : (a : ℝ) < aR PD.p (hpar n b S + η) + 1 := ha ▸ Nat.ceil_lt_add_one haR0
  have hale : aR PD.p (hpar n b S + η) ≤ a := ha ▸ Nat.le_ceil _
  have ha1 : 1 ≤ a := by
    have : (1 : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hab : 2 * a + η ≤ b i := by
    have : ((2 * a + η : ℕ) : ℝ) < ((b i + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.1 this
    omega
  have hbh : b i ≤ hpar n b S := by
    unfold hpar
    have := Finset.le_sup (f := b) (Finset.mem_univ i)
    omega

  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ, Bd = (3 * (a : ℝ) + S + 2 * η - 1) / ((PD.p : ℝ) - 1) +
      Real.logb PD.p ((hpar n b S + η : ℕ) : ℝ) := ⟨_, rfl⟩
  have hpos : (0 : ℝ) < (PD.p : ℝ) - 1 := by linarith
  have hH1 : (1 : ℝ) ≤ ((hpar n b S + η : ℕ) : ℝ) := by
    have : 1 ≤ hpar n b S + η := by omega
    exact_mod_cast this
  have hp1 : (1 : ℝ) < PD.p := by linarith
  have hB0 : 0 ≤ Bd := by
    rw [hBd]
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    have hη0 : (0 : ℝ) ≤ η := Nat.cast_nonneg _
    have h1 : 0 ≤ (3 * (a : ℝ) + S + 2 * η - 1) / ((PD.p : ℝ) - 1) :=
      div_nonneg (by linarith) hpos.le
    have h2 := Real.logb_nonneg hp1 hH1
    linarith
  refine ⟨⌊Bd⌋₊, ?_, ?_⟩
  · have hfl : (⌊Bd⌋₊ : ℝ) ≤ Bd := Nat.floor_le hB0
    have h1 : (3 * (a : ℝ) + S + 2 * η - 1) / ((PD.p : ℝ) - 1) ≤
        (3 * aR PD.p (hpar n b S + η) + S + 2 * η) / ((PD.p : ℝ) - 1) + 1 := by
      rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
      linarith
    have h2 : Real.logb PD.p ((hpar n b S + η : ℕ) : ℝ) ≤ lam PD.p (hpar n b S + η) - 1 := by
      unfold lam
      have := Real.logb_le_logb_of_le hp1 (by linarith : (0 : ℝ) < ((hpar n b S + η : ℕ) : ℝ))
        (by linarith : ((hpar n b S + η : ℕ) : ℝ) ≤ 2 * ((hpar n b S + η : ℕ) : ℝ))
      linarith
    calc (⌊Bd⌋₊ : ℝ) ≤ Bd := hfl
      _ = (3 * (a : ℝ) + S + 2 * η - 1) / ((PD.p : ℝ) - 1) +
          Real.logb PD.p ((hpar n b S + η : ℕ) : ℝ) := hBd
      _ ≤ _ := by linarith
  intro x la hP
  have hxN : x ∈ W.N T₂ := hP.1
  have hxe : (letE i : LetA O n) • x = x := hP.2.1.1
  have hxΔ : ∀ δ ∈ W.DelF, W.γD T₂ δ x = x := hP.2.1.2
  have hxl : x ∈ W.Nl T₂ i := mem_letter_of_idempotent_smul W hxN hxe

  have hJL : Formalism.MainNotions.LiftingTheory.JumpsLet W T₁ (fun _ => hpar n b S + η) (fun _ => hpar n b S + η) := by
    intro j τ hτ u hu
    have h1 := hjump j τ hτ u hu
    have hbj : b j + S ≤ hpar n b S := by
      unfold hpar
      have := Finset.le_sup (f := b) (Finset.mem_univ j)
      omega
    unfold JumpWinS at h1
    split_ifs at h1 <;> simp only [Set.mem_union, Set.mem_Icc] at h1 ⊢ <;> omega
  have hK := ((hQ d T₁ T₂ F b S η m _ _ hS hJL).1 i).2.2
  rw [← ha] at hK

  obtain ⟨y₀, hy₀, hy₀F⟩ := Submodule.mem_map.1 (hK x hxl)
  have htx : ∀ δ ∈ W.DelF, W.γD T₂ δ (Formalism.MainNotions.LiftingTheory.qp W ^ a • x) = Formalism.MainNotions.LiftingTheory.qp W ^ a • x := by
    intro δ hδ
    rw [gammaD_smul_letA, map_pow, gammaA_q_of_mem_delta W hπΔ δ hδ, hxΔ δ hδ]
  obtain ⟨y₂, hy₂N, hy₂F⟩ := exists_invariant_preimage_average W hΔ F i hy₀ htx hy₀F
  let qi : W.EE := ((hq.unit⁻¹ : W.EEˣ) : W.EE)
  have hqz : Formalism.MainNotions.LiftingTheory.qp W ^ a • (qi ^ a • y₂) = y₂ := by
    rw [← algebraMap_smul W.EE (Formalism.MainNotions.LiftingTheory.qp W ^ a), smul_smul, map_pow, ← mul_pow,
      hq.mul_val_inv, one_pow, one_smul]
  have hFz : W.map F (qi ^ a • y₂) = x := by
    have hqa : IsUnit (algebraMap (LetA O n) W.EE (Formalism.MainNotions.LiftingTheory.qp W ^ a)) := by
      rw [map_pow]; exact hq.pow a
    refine (hqa.smul_left_cancel).1 ?_
    rw [algebraMap_smul, algebraMap_smul, ← map_letA_smul_comm, hqz, hy₂F]
  have hX : ∀ (τ : K →ₐ[Qp] LL) (u : ℤ) (j : ℕ), Formalism.MainNotions.LiftingTheory.Over W τ i → IsJumpV PD T₁.ρ τ u →
      1 ≤ j → j ≤ a → u + (j : ℤ) ∈ Finset.Icc ((b i : ℤ) + 1) ((b i : ℤ) + S + a) ∪
        Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a) := by
    intro τ u j hτ hu hj1 hj2
    have h1 := hjump i τ hτ u hu
    unfold JumpWinS at h1
    rw [if_neg (by omega)] at h1
    simp only [Set.mem_union, Set.mem_Icc, Finset.mem_union, Finset.mem_Icc] at h1 ⊢
    omega
  have hC := hC4 hA T₁ hsur.1 i a ha1 dop₁ hd₁ cc hcc _ hX (qi ^ a • y₂) (by
    change Formalism.MainNotions.LiftingTheory.InNΔi W T₁ i (Formalism.MainNotions.LiftingTheory.qp W ^ a • (qi ^ a • y₂))
    rw [hqz]
    exact hy₂N)

  obtain ⟨w, ⟨⟨-, hwΔ⟩, hwl⟩, hP1⟩ := h56 d T₁ T₂ F b S η m hS i hi dop₂ hd₂ cc hcc x la hP
  rw [← ha] at hP1
  obtain ⟨y₁', hy₁', hy₁F'⟩ := Submodule.mem_map.1 (hK w hwl)
  have htw : ∀ δ ∈ W.DelF, W.γD T₂ δ (Formalism.MainNotions.LiftingTheory.qp W ^ a • w) = Formalism.MainNotions.LiftingTheory.qp W ^ a • w := by
    intro δ hδ
    rw [gammaD_smul_letA, map_pow, gammaA_q_of_mem_delta W hπΔ δ hδ, hwΔ δ hδ]
  obtain ⟨y₁, hy₁N, hy₁F⟩ := exists_invariant_preimage_average W hΔ F i hy₁' htw hy₁F'

  have hdis : Disjoint (Finset.Icc ((b i : ℤ) - a + 1) (b i : ℤ))
      (Finset.Icc ((b i : ℤ) + 1) ((b i : ℤ) + S + a) ∪ Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a)) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_union, Finset.mem_Icc] at hu hu'
    omega
  have hval : ∀ a' ∈ Finset.Icc ((b i : ℤ) - a + 1) (b i : ℤ) ∪
      (Finset.Icc ((b i : ℤ) + 1) ((b i : ℤ) + S + a) ∪ Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a)),
      ∀ b' ∈ Finset.Icc ((b i : ℤ) - a + 1) (b i : ℤ) ∪
      (Finset.Icc ((b i : ℤ) + 1) ((b i : ℤ) + S + a) ∪ Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a)),
      a' ≠ b' → v (algebraMap O LL (cc a' - cc b')) =
        ((0 + padicValInt PD.p (a' - b') : ℕ) : WithTop ℚ) := by
    intro a' _ b' _ h
    rw [zero_add]
    exact valuation_cc_sub W hRN cc hcc a' b' h
  have hE : ∀ j₀ ∈ Finset.Icc ((b i : ℤ) - a + 1) (b i : ℤ),
      v (algebraMap O LL ((∏ b' ∈ Finset.Icc ((b i : ℤ) + 1) ((b i : ℤ) + S + a) ∪
          Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a), (X - C (cc b'))).eval (cc j₀))) +
        v (algebraMap O LL ((derivative (∏ b' ∈ Finset.Icc ((b i : ℤ) - a + 1) (b i : ℤ),
          (X - C (cc b')))).eval (cc j₀))) ≤ ((⌊Bd⌋₊ : ℕ) : WithTop ℚ) := by
    intro j₀ hj₀
    have hj₀' := Finset.disjoint_left.1 hdis hj₀
    rw [derivative_prod_sub_eval _ cc j₀ hj₀, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    rw [map_prod (algebraMap O LL), map_prod (algebraMap O LL), addValuation_prod v, addValuation_prod v]
    have e2 : ∀ b' ∈ Finset.Icc ((b i : ℤ) + 1) ((b i : ℤ) + S + a) ∪
        Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a),
        v (algebraMap O LL (cc j₀ - cc b')) = ((padicValInt PD.p (j₀ - b') : ℕ) : WithTop ℚ) :=
      fun b' hb' => valuation_cc_sub W hRN cc hcc j₀ b' (fun h => hj₀' (h ▸ hb'))
    have e1 : ∀ b' ∈ (Finset.Icc ((b i : ℤ) - a + 1) (b i : ℤ)).erase j₀,
        v (algebraMap O LL (cc j₀ - cc b')) = ((padicValInt PD.p (j₀ - b') : ℕ) : WithTop ℚ) :=
      fun b' hb' => valuation_cc_sub W hRN cc hcc j₀ b' (Finset.ne_of_mem_erase hb').symm
    rw [Finset.sum_congr rfl e2, Finset.sum_congr rfl e1, ← Nat.cast_sum, ← Nat.cast_sum,
      ← Nat.cast_add, ← WithTop.coe_natCast, ← WithTop.coe_natCast, WithTop.coe_le_coe, Nat.cast_le]
    apply Nat.le_floor
    have h11 := FactorialSumBounds.sum_erase_add_sum_le PD.p a (b i) S η (hpar n b S) hab hbh _ subset_rfl j₀ hj₀
    rw [hBd]
    push_cast at h11 ⊢
    linarith
  have hlag := hL _ _ 0 cc hdis hval ⌊Bd⌋₊ hE
  let fO : W.DD T₁ →ₗ[O] W.DD T₂ := ((W.map F).restrictScalars (LetA O n)).restrictScalars O
  have hf : ∀ y, fO (dop₁ y) = dop₂ (fO y) := fun y => map_comm_derivation W F hπ dop₁ hd₁ dop₂ hd₂ y
  have h2' : fO (aeval dop₁ (∏ x ∈ Finset.Icc ((b i : ℤ) + 1) ((b i : ℤ) + S + a) ∪
      Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a), (X - C (cc x))) (qi ^ a • y₂)) =
      aeval dop₂ (∏ x ∈ Finset.Icc ((b i : ℤ) + 1) ((b i : ℤ) + S + a) ∪
        Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a), (X - C (cc x))) x := by
    rw [FactorialSumBounds.linearMap_aeval_apply_comm_of_intertwine fO dop₁ dop₂ hf]
    exact congrArg _ hFz
  obtain ⟨y, hyN, hyF⟩ := FactorialSumBounds.exists_mem_map_eq_smul fO dop₁ dop₂ hf (invariantLetter W T₁ i)
    (derivation_preserves_invariants W i hπ hmod₁ dop₁ hd₁) _ _ _ hlag x ⟨y₁, hy₁N, hy₁F.trans hP1.symm⟩
    ⟨_, hC, h2'⟩
  obtain ⟨⟨hyN1, hyΔ⟩, hyl⟩ := hyN
  exact ⟨y, hyN1, ⟨idempotent_smul_of_mem_letter W hyl, hyΔ⟩, hyF⟩
end Formalism.MainNotions.RamifiedCoefficientChains.S9

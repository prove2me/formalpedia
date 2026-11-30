-- Prove2me | solution 1 for GlobalTheory.TorusLip.torus_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:30.222738+00:00
-- url     : https://prove2.me/submissions/e9391983-388e-44be-a806-cc0c60d4ed21

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBoundStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_4b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneParameterConjugationBound
import Theorems.hex_bf.hex_56.Thm_GlobalTheory_TorusLip_torus_lipschitz_l2_bound
import Theorems.hex_2e.hex_5e.Thm_GlobalTheory_TorusLip_integrable_coef
import Theorems.hex_f2.hex_bd.Thm_GlobalTheory_TorusLip_ftc
import Theorems.hex_19.hex_45.Thm_GlobalTheory_TorusLip_integral_right
import Theorems.hex_7f.hex_0d.Thm_GlobalTheory_TorusLip_isURep_umat
import Theorems.hex_4d.hex_9e.Thm_GlobalTheory_TorusLip_onePar
import Theorems.hex_f4.hex_60.Thm_GlobalTheory_TorusLip_conj_facts
import Theorems.hex_8d.hex_41.Thm_GlobalTheory_TorusLip_norm_shift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c6.hex_a2.Thm_GlobalTheory_Count_Cartan_cartan_distances
import Theorems.hex_c9.hex_3b.Thm_GlobalTheory_Dec_IsURep_integrable_coef
import Theorems.hex_88.hex_f0.Thm_GlobalTheory_LieONB_exists_orthonormal_basis
import Theorems.hex_a0.hex_f0.Thm_GlobalTheory_T_haar_subgroup_bi_invariant
import Theorems.hex_41.hex_b2.Thm_GlobalTheory_T_unipotentRadical_volume_growth
import Theorems.hex_73.hex_df.Thm_GlobalTheory_T_unitary_rep_matrix_coefficient_bound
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.TorusLip
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.TorusLip
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (W : Submodule ℂ (Fin n → ℂ)) (ν : Measure (UJ ε)), IsIsoC ε W → IsHaarSub (NW ε W) ν → ∀ β : UJ ε → ENNReal, Measurable β → (∀ y, β y ≠ ⊤) → (∀ y, ∫⁻ m, β (m⁻¹ * y) ∂ν = 1) → ∀ (a : ℝ → UJ ε) (Hm : Matrix (Fin n) (Fin n) ℂ), inP ε Hm → (∀ s : ℝ, umat (a s) = NormedSpace.exp ((s : ℂ) • Hm)) → (∀ g : UJ ε, ∃ k : UJ ε, umat k ∈ Kset ε ∧ ∀ s, a s * g * (k⁻¹ * a s * k)⁻¹ * g⁻¹ ∈ NW ε W) → ∀ κ : ℝ, (∀ s, ν.map (fun m => a s * m * (a s)⁻¹) = ENNReal.ofReal (Real.exp (κ * s)) • ν) → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (d c : ℝ) (w : H) (L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] H), IsURepOn (UJset ε) σ → IsFdeg (muG ε) σ d → 8 * n * rkR ε < c → (∀ X, inG ε X → HasDerivAt (fun s : ℝ => σ (NormedSpace.exp ((s : ℂ) • X)) w) (L X) 0) → ∃ C₀ : ℝ, ∀ v : H, (∃ C : ℝ, ∀ g : UJ ε, ‖⟪v, σ (umat g) w⟫_ℂ‖ ≤ C * Real.exp (-(c * dOp (umat g)))) → (∃ C : ℝ, ∀ g : UJ ε, ‖⟪v, σ (umat g) v⟫_ℂ‖ ≤ C * Real.exp (-(c * dOp (umat g)))) → (∀ X, inG ε X → (∃ C : ℝ, ∀ g : UJ ε, ‖⟪v, σ (umat g) (L X)⟫_ℂ‖ ≤ C * Real.exp (-(c * dOp (umat g))))) → ∀ s : ℝ, |s| ≤ 1 → ∫ g : UJ ε, (β g).toReal * ‖(∫ m, ⟪v, σ (umat (m * (a s * g))) w⟫_ℂ ∂ν) - (∫ m, ⟪v, σ (umat (m * g)) w⟫_ℂ ∂ν)‖ ^ 2 ∂(muG ε) ≤ C₀ * s ^ 2 * (∫ m, ⟪v, σ (umat m) v⟫_ℂ ∂ν).re := by
  intro n ε W ν hW hν β hβ hβt hβ1 a Hm hHm ha hconj κ hκ H _ _ _ σ d c w L hσ hd hc hL
  obtain ⟨E, hE1, -, hE3⟩ := GlobalTheory.LieONB.exists_orthonormal_basis n ε
  refine ⟨((Hm * Hmᴴ).trace).re * Real.exp |κ| * ∑ i, ‖L (E i)‖ ^ 2 / d, ?_⟩
  intro v hvw hvv hvL s hs
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have e : ∀ g : UJ ε, (∫ m, ⟪v, σ (umat (m * (a s * g))) w⟫_ℂ ∂ν) -
        (∫ m, ⟪v, σ (umat (m * g)) w⟫_ℂ ∂ν) = 0 := by
      intro g; rw [sub_eq_zero]; congr 1
    have hz : ∑ i : Fin (0 ^ 2), ‖L (E i)‖ ^ 2 / d = 0 :=
      Finset.sum_eq_zero (fun i _ => absurd i.2 (by simp))
    rw [hz]
    simp [e]
  have hn : 1 ≤ n := hnpos
  have hρ : IsURep (fun g : UJ ε => σ (umat g)) := isURep_umat hσ
  have cd := GlobalTheory.Count.Cartan.cartan_distances n ε
  have hinv : ∀ g : UJ ε, dOp (umat g⁻¹) = dOp (umat g) := fun g => (cd.2.1 g g hn).2.1
  have hsub : ∀ g g' : UJ ε, dOp (umat (g * g')) ≤ dOp (umat g) + dOp (umat g') :=
    fun g g' => (cd.2.1 g g' hn).2.2.1
  have hδc : Continuous fun g : UJ ε => dOp (umat g) := cd.2.2.2.2
  have hnr : (0:ℝ) ≤ (n:ℝ) * (rkR ε : ℝ) := mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg _)
  have hc0 : 0 ≤ c := by nlinarith
  have hνint : Integrable (fun m : UJ ε => Real.exp (-(c * dOp (umat m)))) ν :=
    (GlobalTheory.T.unipotentRadical_volume_growth n ε W ν hW hν).2 c (by nlinarith)
  haveI : SigmaFinite ν := by
    obtain ⟨C, hC⟩ := (GlobalTheory.T.unipotentRadical_volume_growth n ε W ν hW hν).1
    exact ({ set := fun k : ℕ => {m : UJ ε | dOp (umat m) ≤ k}
             set_mem := fun _ => Set.mem_univ _
             finite := fun k => (hC k (Nat.cast_nonneg k)).trans_lt ENNReal.ofReal_lt_top
             spanning := Set.eq_univ_of_forall fun m =>
               Set.mem_iUnion.2 ⟨⌈dOp (umat m)⌉₊, show dOp (umat m) ≤ (⌈dOp (umat m)⌉₊ : ℝ) from Nat.le_ceil _⟩ } :
             ν.FiniteSpanningSetsIn Set.univ).sigmaFinite
  have hNW := GlobalTheory.T.haar_subgroup_bi_invariant n ε W ν hW hν
  obtain ⟨haC, -, -, hainv⟩ := onePar ha
  have hnorm : ∀ X, inG ε X → ((X * Xᴴ).trace).re = ∑ i, (((X * (E i)ᴴ).trace).re) ^ 2 := by
    intro X hX
    have hXe := hE3 X hX
    have h1 : X * Xᴴ = ∑ i, ((((X * (E i)ᴴ).trace).re : ℝ) : ℂ) • (E i * Xᴴ) := by
      calc X * Xᴴ = (∑ i, ((((X * (E i)ᴴ).trace).re : ℝ) : ℂ) • E i) * Xᴴ := by rw [← hXe]
        _ = _ := by rw [Finset.sum_mul]; simp_rw [Matrix.smul_mul]
    have h2 : ∀ i, ((E i * Xᴴ).trace).re = ((X * (E i)ᴴ).trace).re := by
      intro i
      have : E i * Xᴴ = (X * (E i)ᴴ)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [this, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
    rw [h1, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, h2, sq]
  have hM : 0 ≤ ((Hm * Hmᴴ).trace).re := by
    rw [hnorm Hm hHm.1]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hΦ : ∀ i, Continuous fun p : ℝ × UJ ε =>
      ∫ m, ⟪v, σ (umat (m * (a p.1 * p.2))) (L (E i))⟫_ℂ ∂ν := by
    intro i
    have hu := hvL (E i) (hE1 i).1
    have hc' := (GlobalTheory.T.unitary_rep_matrix_coefficient_bound n ε W ν hW hν β hβ hβt hβ1 H σ d c (L (E i)) v v hσ hd hc hu hu hvv).1
    exact hc'.comp ((haC.comp continuous_fst).mul continuous_snd)
  have hB : ∀ i (t : ℝ), |t| ≤ 1 →
      Integrable (fun g => (β g).toReal * ‖∫ m, ⟪v, σ (umat (m * (a t * g))) (L (E i))⟫_ℂ ∂ν‖ ^ 2) (muG ε) ∧
      ∫ g, (β g).toReal * ‖∫ m, ⟪v, σ (umat (m * (a t * g))) (L (E i))⟫_ℂ ∂ν‖ ^ 2 ∂(muG ε) ≤
        Real.exp |κ| * ((∫ m, ⟪v, σ (umat m) v⟫_ℂ ∂ν).re * (‖L (E i)‖ ^ 2 / d)) := by
    intro i t ht
    have h2 : ν.map (fun m => (a t)⁻¹ * m * (a t)⁻¹⁻¹) = ENNReal.ofReal (Real.exp (-(κ * t))) • ν := by
      have := hκ (-t); rw [← hainv t, mul_neg] at this; exact this
    obtain ⟨hI, hE⟩ := norm_shift hn hW hν hβ hβt hβ1 (hκ t) h2 hσ hd hc (hvL (E i) (hE1 i).1) hvv
    refine ⟨hI, ?_⟩
    have h0 : 0 ≤ ∫ g, (β g).toReal * ‖∫ m, ⟪v, σ (umat (m * (a t * g))) (L (E i))⟫_ℂ ∂ν‖ ^ 2 ∂(muG ε) :=
      integral_nonneg (fun g => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    rw [hE] at h0 ⊢
    have hexp : Real.exp (-(κ * t)) ≤ Real.exp |κ| := by
      apply Real.exp_le_exp.mpr
      have : |κ * t| ≤ |κ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg κ) ht
      linarith [neg_le_abs (κ * t)]
    exact mul_le_mul_of_nonneg_right hexp ((mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1 h0)
  have hD : ∀ g : UJ ε, ∃ y : Fin (n ^ 2) → ℝ, ∑ i, y i ^ 2 ≤ ((Hm * Hmᴴ).trace).re ∧
      (∫ m, ⟪v, σ (umat (m * (a s * g))) w⟫_ℂ ∂ν) - (∫ m, ⟪v, σ (umat (m * g)) w⟫_ℂ ∂ν) =
        ∫ t in (0:ℝ)..s, ∑ i, (y i : ℂ) * ∫ m, ⟪v, σ (umat (m * (a t * g))) (L (E i))⟫_ℂ ∂ν := by
    intro g
    obtain ⟨k, hk, hkn⟩ := hconj g
    obtain ⟨hXg, htr, hexpg⟩ := conj_facts hk hHm.1
    set Xg := umat k⁻¹ * Hm * umat k with hXgdef
    refine ⟨fun i => ((Xg * (E i)ᴴ).trace).re, ?_, ?_⟩
    · show ∑ i, (((Xg * (E i)ᴴ).trace).re) ^ 2 ≤ ((Hm * Hmᴴ).trace).re
      rw [← hnorm Xg hXg, htr]
    obtain ⟨b, hbdef⟩ : ∃ b : ℝ → UJ ε, b = fun t => k⁻¹ * a t * k := ⟨_, rfl⟩
    have hbX : ∀ t : ℝ, umat (b t) = NormedSpace.exp ((t : ℂ) • Xg) := by
      intro t
      rw [hexpg t, hbdef]
      show umat k⁻¹ * umat (a t) * umat k = _
      rw [ha t]
    obtain ⟨hbc, hb0, hbh, -⟩ := onePar hbX
    have hder : HasDerivAt (fun t : ℝ => σ (umat (b t)) w) (L Xg) 0 := by
      have e : (fun t : ℝ => σ (umat (b t)) w) = fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • Xg)) w := by
        funext t; rw [hbX]
      rw [e]; exact hL Xg hXg
    have hF : (∫ m, ⟪v, σ (umat (m * (g * b s))) w⟫_ℂ ∂ν) - ∫ m, ⟪v, σ (umat (m * g)) w⟫_ℂ ∂ν =
        ∫ t in (0:ℝ)..s, ∫ m, ⟪v, σ (umat (m * (g * b t))) (L Xg)⟫_ℂ ∂ν :=
      ftc (ρ := fun g : UJ ε => σ (umat g)) (δ := fun g : UJ ε => dOp (umat g)) hρ hδc hinv hsub hc0
        hνint hbc hb0 hbh hder hvw (hvL Xg hXg) g s
    have hinvar : ∀ (t : ℝ) (u : H), ∫ m, ⟪v, σ (umat (m * (g * b t))) u⟫_ℂ ∂ν =
        ∫ m, ⟪v, σ (umat (m * (a t * g))) u⟫_ℂ ∂ν := by
      intro t u
      have hn' : a t * g * (b t)⁻¹ * g⁻¹ ∈ NW ε W := by rw [hbdef]; exact hkn t
      have key := integral_right (hNW.1 _ hn') (fun m => ⟪v, σ (umat (m * (g * b t))) u⟫_ℂ)
      rw [← key]
      congr 1; funext m
      have e : m * (a t * g * (b t)⁻¹ * g⁻¹) * (g * b t) = m * (a t * g) := by group
      simp only [e]
    have hint_i : ∀ (t : ℝ) i, Integrable (fun m => ⟪v, σ (umat (m * (a t * g))) (L (E i))⟫_ℂ) ν :=
      fun t i => integrable_coef (ρ := fun g : UJ ε => σ (umat g)) (δ := fun g : UJ ε => dOp (umat g))
        hρ hinv hsub hc0 hνint (hvL (E i) (hE1 i).1) (a t * g)
    have hLX : L Xg = ∑ i, (((Xg * (E i)ᴴ).trace).re) • L (E i) := by
      conv_lhs => rw [hE3 Xg hXg]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← map_smul]; congr 1
    have hDform : ∀ t : ℝ, ∫ m, ⟪v, σ (umat (m * (a t * g))) (L Xg)⟫_ℂ ∂ν =
        ∑ i, ((((Xg * (E i)ᴴ).trace).re : ℝ) : ℂ) *
          ∫ m, ⟪v, σ (umat (m * (a t * g))) (L (E i))⟫_ℂ ∂ν := by
      intro t
      rw [hLX]
      have hpt : ∀ m : UJ ε, ⟪v, σ (umat (m * (a t * g))) (∑ i, (((Xg * (E i)ᴴ).trace).re) • L (E i))⟫_ℂ =
          ∑ i, ((((Xg * (E i)ᴴ).trace).re : ℝ) : ℂ) * ⟪v, σ (umat (m * (a t * g))) (L (E i))⟫_ℂ := by
        intro m
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [ContinuousLinearMap.map_smul_of_tower, ← Complex.coe_smul, inner_smul_right]
      simp only [hpt]
      rw [integral_finset_sum _ (fun i _ => (hint_i t i).const_mul _)]
      simp_rw [integral_const_mul]
    show (∫ m, ⟪v, σ (umat (m * (a s * g))) w⟫_ℂ ∂ν) - (∫ m, ⟪v, σ (umat (m * g)) w⟫_ℂ ∂ν) =
      ∫ t in (0:ℝ)..s, ∑ i, ((((Xg * (E i)ᴴ).trace).re : ℝ) : ℂ) *
        ∫ m, ⟪v, σ (umat (m * (a t * g))) (L (E i))⟫_ℂ ∂ν
    rw [← hinvar s w, hF]
    congr 1; funext t
    rw [hinvar t, hDform t]
  have key := torus_lipschitz_l2_bound (muG ε) (fun g => (β g).toReal) hβ.ennreal_toReal (fun g => ENNReal.toReal_nonneg)
    (fun i t g => ∫ m, ⟪v, σ (umat (m * (a t * g))) (L (E i))⟫_ℂ ∂ν) hΦ
    (fun g => (∫ m, ⟪v, σ (umat (m * (a s * g))) w⟫_ℂ ∂ν) - ∫ m, ⟪v, σ (umat (m * g)) w⟫_ℂ ∂ν)
    ((Hm * Hmᴴ).trace).re s hM hs
    (fun i => Real.exp |κ| * ((∫ m, ⟪v, σ (umat m) v⟫_ℂ ∂ν).re * (‖L (E i)‖ ^ 2 / d))) hD hB
  refine key.trans (le_of_eq ?_)
  have hs' : ∑ i, Real.exp |κ| * ((∫ m, ⟪v, σ (umat m) v⟫_ℂ ∂ν).re * (‖L (E i)‖ ^ 2 / d)) =
      Real.exp |κ| * (∫ m, ⟪v, σ (umat m) v⟫_ℂ ∂ν).re * ∑ i, ‖L (E i)‖ ^ 2 / d := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs']; ring
end GlobalTheory.TorusLip

-- Prove2me | solution 1 for GlobalTheory.ConstTermZero.form_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:53:01.719197+00:00
-- url     : https://prove2.me/submissions/39891d42-cf3c-4388-9a29-ad73ef47b0e9

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_5c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCutoffFibreIntegralOneSubgroupStatement
import Definitions.hex_1c.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorDifferentiableStatement
import Definitions.hex_8e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneParameterConjugationBoundStatement
import Definitions.hex_96.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusModulusUnipotentRadicalUnitaryGroupStatement
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBoundStatement
import Definitions.hex_19.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeffEqZeroOfLipschitzUnitaryFlowDecayStatement
import Definitions.hex_cc.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroupStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DecayOfMemSpan
import Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanDecay
import Definitions.hex_69.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepFormalDegreeBound
import Theorems.hex_aa.hex_53.Thm_GlobalTheory_ConstTermZero_inner_move
import Theorems.hex_23.hex_c1.Thm_GlobalTheory_ConstTermZero_act_mul
import Theorems.hex_be.hex_33.Thm_GlobalTheory_ConstTermZero_form_add_le
import Theorems.hex_8f.hex_22.Thm_GlobalTheory_ConstTermZero_integral_conj
import Theorems.hex_c2.hex_95.Thm_GlobalTheory_ConstTermZero_Decays_integrable
import Theorems.hex_db.hex_23.Thm_GlobalTheory_ConstTermZero_exists_form
import Theorems.hex_e6.hex_4d.Thm_GlobalTheory_ConstTermZero_torus_decay
import Theorems.hex_11.hex_64.Thm_GlobalTheory_ConstTermZero_exp_sub_one_sq_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_T_coeff_eq_zero_of_lipschitz_unitary_flow_decay
import Theorems.hex_12.hex_72.Thm_GlobalTheory_TorusLip_inner_move
import Theorems.hex_94.hex_d8.Thm_GlobalTheory_TorusLip_integral_conj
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
noncomputable section
open GlobalTheory GlobalTheory.ConstTermZero
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.ConstTermZero
theorem _root_.solution {ρ : G → (H →L[ℂ] H)} (hρ : IsURep ρ) {D : G → ℝ} {c τ r κ C₀ : ℝ} (hτ : 0 ≤ τ) (hc : 3 * τ < c)
    (hr : 0 < r) (hκ : |κ| ≤ 2 * τ) {μ ν : Measure G} {N : Set G} (hN : ν Nᶜ = 0)
    (hD : ∀ g g', D (g * g') ≤ D g + D g') (hDi : ∀ g, D g⁻¹ = D g)
    (hi : ∀ b, τ < b → Integrable (fun m => Real.exp (-(b * D m))) ν) {a : ℝ → G}
    (ha0 : a 0 = 1) (hadd : ∀ s t, a (s + t) = a s * a t) (ha : ∀ s, D (a s) ≤ |s|)
    (ha' : ∀ s, ∀ m ∈ N, |s| ≤ D (m * a s))
    (hmod : ∀ s, ν.map (fun m => a s * m * (a s)⁻¹) = ENNReal.ofReal (Real.exp (κ * s)) • ν)
    (V : Submodule ℂ H) (hV : ∀ g, ∀ v ∈ V, ρ g v ∈ V) (hdec : ∀ v ∈ V, ∀ u ∈ V, Decays ρ D c v u)
    {w : H} (hw : w ∈ V) (β : G → ENNReal)
    (hnorm : ∀ v ∈ V, ∫ g, ((β g).toReal : ℂ) * ((∫ m, ⟪v, ρ (m * g) w⟫_ℂ ∂ν) *
      star (∫ m, ⟪v, ρ (m * g) w⟫_ℂ ∂ν)) ∂μ = (∫ m, ⟪v, ρ m v⟫_ℂ ∂ν) * (r : ℂ))
    (hlip : ∀ v ∈ V, ∀ s : ℝ, |s| ≤ 1 → ∫ g, (β g).toReal * ‖(∫ m, ⟪v, ρ (m * (a s * g)) w⟫_ℂ ∂ν) -
      (∫ m, ⟪v, ρ (m * g) w⟫_ℂ ∂ν)‖ ^ 2 ∂μ ≤ C₀ * s ^ 2 * (∫ m, ⟪v, ρ m v⟫_ℂ ∂ν).re) :
    ∀ v ∈ V, ∫ m, ⟪v, ρ m v⟫_ℂ ∂ν = 0 := by
  have hc0 : 0 ≤ c := by linarith
  have hint : ∀ v ∈ V, ∀ u ∈ V, Integrable (fun m => ⟪v, ρ m u⟫_ℂ) ν := fun v hv u hu =>
    (hdec v hv u hu).integrable hρ (hi c (by linarith))
  obtain ⟨I, hI⟩ := exists_form ρ ν V hint
  have hainv : ∀ s, (a s)⁻¹ = a (-s) := fun s => by
    rw [inv_eq_iff_mul_eq_one, ← hadd, add_neg_cancel, ha0]

  have hnorm' : ∀ v : V, I v v = (((∫ g, (β g).toReal * ‖∫ m, ⟪(v : H), ρ (m * g) w⟫_ℂ ∂ν‖ ^ 2 ∂μ) / r : ℝ) : ℂ) := by
    intro v
    have h := hnorm v v.2
    rw [hI, Complex.ofReal_div, eq_div_iff (by exact_mod_cast hr.ne'), ← h, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hpos : ∀ v : V, 0 ≤ I v v := by
    intro v
    rw [hnorm']
    exact_mod_cast div_nonneg (integral_nonneg fun g => by positivity) hr.le

  let R : G → V →ₗ[ℂ] V := fun g => (ρ g : H →ₗ[ℂ] H).restrict (hV g)
  have hR : ∀ g (v : V), ((R g v : V) : H) = ρ g v := fun _ _ => rfl
  have key : ∀ s (x : H) (u : H), ∫ m, ⟪ρ (a s) x, ρ m u⟫_ℂ ∂ν =
      (Real.exp (κ * (-s)) : ℂ) * ∫ m, ⟪x, ρ m (ρ (a (-s)) u)⟫_ℂ ∂ν := by
    intro s x u
    rw [← integral_conj (hmod (-s)) (fun m => ⟪x, ρ m (ρ (a (-s)) u)⟫_ℂ) (continuous_const.inner (hρ.2.2.2 _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
    simp only []
    rw [inner_move hρ, ← act_mul hρ, ← act_mul hρ, hainv, inv_mul_cancel_right]
  let U : ℝ → V →ₗ[ℂ] V := fun s => ((Real.exp (κ / 2 * s) : ℝ) : ℂ) • R (a s)
  have hU : ∀ s (v : V), U s v = ((Real.exp (κ / 2 * s) : ℝ) : ℂ) • R (a s) v := fun _ _ => rfl
  intro v hv
  rw [← hI ⟨v, hv⟩ ⟨v, hv⟩]
  obtain ⟨K, hK0, hK⟩ := exp_sub_one_sq_le (-(κ / 2))
  refine GlobalTheory.T.coeff_eq_zero_of_lipschitz_unitary_flow_decay V I U (2 * K * (|C₀| / r) + 2 * K) ⟨v, hv⟩ hpos ?_ ?_ ?_ ?_ ?_
  · ext x
    simp [hU, hR, ha0, hρ.1]
  · intro s t
    ext x
    simp only [LinearMap.comp_apply, hU, map_smul, Submodule.coe_smul, hR, hadd, act_mul hρ, smul_smul, mul_add,
      Real.exp_add, Complex.ofReal_mul]
  · intro s x y
    simp only [hU, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, Complex.conj_ofReal,
      RingHom.id_apply]
    rw [hI, hI, hR, hR, key, ← act_mul hρ, ← hadd, neg_add_cancel, ha0, hρ.1, ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
    have : κ / 2 * s + κ / 2 * s + κ * -s = 0 := by ring
    rw [this, Real.exp_zero, Complex.ofReal_one, one_mul]
    rfl
  · intro s x hs
    set z : V := ((Real.exp (κ * s) : ℝ) : ℂ) • R (a s) x - x with hz
    have e1 : U s x - x = ((Real.exp (-(κ / 2) * s) : ℝ) : ℂ) • z +
        ((Real.exp (-(κ / 2) * s) - 1 : ℝ) : ℂ) • x := by
      rw [hz, hU, smul_sub, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_sub, sub_smul]
      have : -(κ / 2) * s + κ * s = κ / 2 * s := by ring
      rw [this]; simp
    have e2 : ∀ g, ∫ m, ⟪(z : H), ρ (m * g) w⟫_ℂ ∂ν =
        (∫ m, ⟪(x : H), ρ (m * (a (-s) * g)) w⟫_ℂ ∂ν) - ∫ m, ⟪(x : H), ρ (m * g) w⟫_ℂ ∂ν := by
      intro g
      have := hI z ⟨ρ g w, hV g w hw⟩
      simp only [act_mul hρ]
      rw [← this, hz]
      simp only [map_sub, LinearMap.map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        Complex.conj_ofReal, hI, hR]
      rw [key, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      simp
    have e3 : (I z z).re ≤ |C₀| / r * s ^ 2 * (I x x).re := by
      have h := hlip x x.2 (-s) (by rwa [abs_neg])
      rw [← hI, neg_sq] at h
      have hx := (Complex.nonneg_iff.1 (hpos x)).1
      rw [hnorm' z, Complex.ofReal_re, div_le_iff₀ hr]
      simp only [e2]
      refine h.trans ?_
      have : |C₀| / r * s ^ 2 * (I x x).re * r = |C₀| * s ^ 2 * (I x x).re := by field_simp
      rw [this]
      gcongr
      exact le_abs_self _
    rw [e1]
    refine (form_add_le I hpos z x _ _).trans ?_
    have hx := (Complex.nonneg_iff.1 (hpos x)).1
    have hz0 := (Complex.nonneg_iff.1 (hpos z)).1
    obtain ⟨k1, k2⟩ := hK s hs
    have b1 : Real.exp (-(κ / 2) * s) ^ 2 * (I z z).re ≤ K * (|C₀| / r * s ^ 2 * (I x x).re) :=
      mul_le_mul k1 e3 hz0 hK0
    have b2 := mul_le_mul_of_nonneg_right k2 hx
    nlinarith
  · obtain ⟨A, hA0, hA⟩ := torus_decay hc0 hN hD hDi (hi (c / 3) (by linarith)) ha ha' (hdec v hv v hv)
    refine ⟨A, c / 3 - τ, by linarith, fun s => ?_⟩
    rw [hU, map_smul, smul_eq_mul, hI, hR, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h := hA s
    simp only [act_mul hρ] at h
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0
    have h1 : κ * s ≤ |κ| * |s| := by rw [← abs_mul]; exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_right hκ (abs_nonneg s)
    nlinarith
end GlobalTheory.ConstTermZero

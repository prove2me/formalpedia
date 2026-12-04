-- Prove2me | solution 1 for Formalism.L2.S.Pv.PeriodG.periodContG_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:46:22.585508+00:00
-- url     : https://prove2.me/submissions/adf0a56d-db65-47a6-a205-f52933736a36

import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_bf.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_GrowthSphericalBound
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Theorems.hex_9e.hex_a4.Thm_Formalism_L2_S_Pv_PeriodG_norm_psiGen
import Theorems.hex_3c.hex_ed.Thm_Formalism_L2_S_Pv_PeriodG_measurableSet_sWN
import Theorems.hex_4c.hex_ac.Thm_Formalism_L2_S_Pv_PeriodG_ae_sWN
import Theorems.hex_69.hex_5e.Thm_Formalism_L2_S_Pv_PeriodG_beInt_contOn
import Theorems.hex_a6.hex_85.Thm_Formalism_FourierDecayAlt_P_B6_gN_pos
import Theorems.hex_11.hex_83.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_pos
import Theorems.hex_23.hex_d9.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_uh_mul
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_b9.hex_90.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_aesm_of_contOn
import Theorems.hex_ff.hex_9f.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_uw_inv
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_bc.hex_50.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_uh_mul
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_ba.hex_b2.Thm_Formalism_FourierDecayAlt_P_growth_spherical_bound
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_3a.hex_6d.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_rp_repOfHC
import Theorems.hex_b1.hex_dd.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_urep_of_DS
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_4e.hex_1b.Thm_P2M_Formalism_MainNotions_BridgeLemma__rp_repOfHC_8f24dfe7964c
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_68.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_decSm
import Theorems.hex_f8.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_uw_inv
import Theorems.hex_02.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_aesm_of_contOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.PeriodG
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp]
namespace Formalism.L2.S.Pv.PeriodG
theorem _root_.solution {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ} {σ : Mat k r → (H →L[ℂ] H)}
    {z : Fin (2 * r + k + 1) → ℂ} (c : Fin r → ℂ) {u : Fin k → ℝ} {π : Mat k r → (Vp →L[ℂ] Vp)}
    {μW μN μG νq : Measure (Mt k r)} {h : ℝ} (m : ℕ)
    (hlam : IsHCParam lam) (hσ : IsDSHpk k r ε lam σ) (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hπ : IsHCTypeW k r z u π) (hW : IsHaarOn (UWset k r z) μW) (hN : IsHaarOn (Nset k r) μN)
    (hG : IsHaarOn (UH (Hpk k r)) μG) (hq : IsQuotMeas μG (muS μW μN) νq)
    (hgap : GapAtLeast ε lam h) (hm : ReciprocityTheory.ChartRestriction.DS.thrStar ε + m < h) (hmA : Formalism.FourierDecayAlt.ThreeDimData.AG k r < m) :
    (∀ v ∈ smoothVecs (k := k) (r := r) σ, ∀ v' ∈ smoothVecs (k := k) (r := r) σ,
      Integrable (beInt σ π (psiGen k r z c) v v') (μW.prod μN)) ∧
    (∀ v' ∈ smoothVecs (k := k) (r := r) σ,
      IsCWCont (k := k) (r := r) σ (fun v => beOp μW μN σ π (psiGen k r z c) v v')) ∧
    (∀ v ∈ smoothVecs (k := k) (r := r) σ,
      IsCWCont (k := k) (r := r) σ (fun v' => beOp μW μN σ π (psiGen k r z c) v v')) := by
  obtain ⟨C, Ws, hWs, hdec⟩ := ReciprocityTheory.ChartRestriction.DS.DecInf.decSm hlam hgap m hm hσ
  have hσU : IsURepOn (UH (Hpk k r)) σ := Formalism.MainNotions.LowestKTypeMultiplicity.urep_of_DS hσ
  obtain ⟨-, hπiso, hπc⟩ := Formalism.MainNotions.LowestKTypeMultiplicity.rp_repOfHC k r z u Vp π hz hT hπ
  have hgr : Integrable (fun p : Mt k r × Mt k r => Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (-(m : ℝ)))
      (μW.prod μN) := Formalism.FourierDecayAlt.P.growth_spherical_bound k r z μW μN μG νq (m : ℝ) hz hT hW hN hG hq hmA
  set S : H → ℝ := fun v => (Ws.map fun w => ‖dsigW (k := k) (r := r) σ w v‖).sum with hS
  have hS0 : ∀ v, 0 ≤ S v := fun v => List.sum_nonneg (by
    intro x hx; obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _)
  have hbd : ∀ v ∈ smoothVecs (k := k) (r := r) σ, ∀ v' ∈ smoothVecs (k := k) (r := r) σ,
      ∀ p ∈ sWN k r z, ‖beInt σ π (psiGen k r z c) v v' p‖ ≤
        C * S v * S v' * Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (-(m : ℝ)) := by
    intro v hv v' hv' p hp
    have hg : (Matrix.of p.1 * Matrix.of p.2 : Mat k r) ∈ UH (Hpk k r) := WeylGroupFacts.uh_mul hp.1.1 hp.2.1
    have hgpos : 0 < Formalism.FourierDecayAlt.B.gN (k := k) (r := r) (Matrix.of p.1 * Matrix.of p.2) := Formalism.FourierDecayAlt.P.B6.gN_pos hg
    have h1 := hdec v hv v' hv' _ hg
    have hinv : ((Matrix.of p.1 : Mat k r))⁻¹ ∈ UWset k r z := WeylGroupFacts.uw_inv hp.1
    have hπn : ‖π ((Matrix.of p.1 : Mat k r))⁻¹‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by rw [hπiso _ hinv x, one_mul])
    unfold beInt
    rw [norm_smul, norm_mul, norm_star, norm_psiGen, mul_one]
    have hrp : Formalism.FourierDecayAlt.B.gN (k := k) (r := r) (Matrix.of p.1 * Matrix.of p.2) ^ (-(m : ℝ)) =
        (Formalism.FourierDecayAlt.B.gN (k := k) (r := r) (Matrix.of p.1 * Matrix.of p.2) ^ m)⁻¹ := by
      rw [Real.rpow_neg hgpos.le, Real.rpow_natCast]
    rw [hrp]
    have hgm : 0 < Formalism.FourierDecayAlt.B.gN (k := k) (r := r) (Matrix.of p.1 * Matrix.of p.2) ^ m := pow_pos hgpos m
    have h2 : ‖⟪v', σ (Matrix.of p.1 * Matrix.of p.2) v⟫_ℂ‖ ≤
        C * S v * S v' * (Formalism.FourierDecayAlt.B.gN (k := k) (r := r) (Matrix.of p.1 * Matrix.of p.2) ^ m)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hgm, mul_comm]
      exact h1
    calc ‖⟪v', σ (Matrix.of p.1 * Matrix.of p.2) v⟫_ℂ‖ * ‖π ((Matrix.of p.1 : Mat k r))⁻¹‖
        ≤ ‖⟪v', σ (Matrix.of p.1 * Matrix.of p.2) v⟫_ℂ‖ * 1 := mul_le_mul_of_nonneg_left hπn (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact h2
  have hae := ae_sWN hW hN
  have hint : ∀ v ∈ smoothVecs (k := k) (r := r) σ, ∀ v' ∈ smoothVecs (k := k) (r := r) σ,
      Integrable (beInt σ π (psiGen k r z c) v v') (μW.prod μN) := by
    intro v hv v' hv'
    refine Integrable.mono' (hgr.const_mul (C * S v * S v')) ?_ ?_
    · exact Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity.aesm_of_contOn (beInt_contOn hσU hπc c v v') (measurableSet_sWN z) hae
    · filter_upwards [hae] with p hp
      exact hbd v hv v' hv' p hp
  set I := ∫ p, Formalism.FourierDecayAlt.B.gN (k := k) (r := r) (Matrix.of p.1 * Matrix.of p.2) ^ (-(m : ℝ)) ∂(μW.prod μN) with hI
  have hnorm : ∀ v ∈ smoothVecs (k := k) (r := r) σ, ∀ v' ∈ smoothVecs (k := k) (r := r) σ,
      ‖beOp μW μN σ π (psiGen k r z c) v v'‖ ≤ C * S v * S v' * I := by
    intro v hv v' hv'
    unfold beOp
    rw [hI, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hgr.const_mul _) (by filter_upwards [hae] with p hp; exact hbd v hv v' hv' p hp)
  refine ⟨hint, fun v' hv' => ⟨C * S v' * I, Ws, fun w hw X hX => (hWs w hw).2 X hX, fun v hv => ?_⟩,
    fun v hv => ⟨C * S v * I, Ws, fun w hw X hX => (hWs w hw).2 X hX, fun v' hv' => ?_⟩⟩
  · calc ‖beOp μW μN σ π (psiGen k r z c) v v'‖ ≤ C * S v * S v' * I := hnorm v hv v' hv'
      _ = C * S v' * I * S v := by ring
  · calc ‖beOp μW μN σ π (psiGen k r z c) v v'‖ ≤ C * S v * S v' * I := hnorm v hv v' hv'
      _ = C * S v * I * S v' := by ring
end Formalism.L2.S.Pv.PeriodG

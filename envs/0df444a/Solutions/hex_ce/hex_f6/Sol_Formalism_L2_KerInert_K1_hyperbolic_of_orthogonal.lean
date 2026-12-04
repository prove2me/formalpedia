-- Prove2me | solution 1 for Formalism.L2.KerInert.K1.hyperbolic_of_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:29:31.807231+00:00
-- url     : https://prove2.me/submissions/2e0dc458-5027-4bc5-b160-101312a6c7fd

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_7d.hex_da.Thm_Formalism_L2_KerInert_K1_cc_sumBe
import Theorems.hex_ef.hex_a6.Thm_Formalism_L2_KerInert_K1_inParamK_eq
import Theorems.hex_1d.hex_ea.Thm_Formalism_L2_KerInert_K1_mvExp_eq
import Theorems.hex_ef.hex_7c.Thm_Formalism_L2_KerInert_K1_map_expS
import Theorems.hex_cc.hex_ff.Thm_Formalism_L2_KerInert_K1_cc_inParam
import Theorems.hex_2c.hex_6e.Thm_Formalism_L2_KerInert_K1_inParam_expS
import Theorems.hex_8f.hex_79.Thm_Formalism_L2_KerInert_K1_map_inParam
import Theorems.hex_5a.hex_4d.Thm_Formalism_L2_KerInert_K1_hasSubst_single_var_log
import Theorems.hex_7c.hex_49.Thm_Formalism_L2_KerInert_K1_cc_renS
import Theorems.hex_51.hex_5b.Thm_Formalism_L2_KerInert_K1_integral_renS
import Theorems.hex_b8.hex_22.Thm_Formalism_L2_KerInert_K1_hasSubst_renS
import Theorems.hex_ad.hex_c8.Thm_Formalism_L2_KerInert_K1_param_hyp
import Theorems.hex_8c.hex_39.Thm_Formalism_L2_KerInert_K1_M_eq
import Theorems.hex_b4.hex_91.Thm_Formalism_L2_KerInert_K1_simeq_sumE
import Theorems.hex_4a.hex_8b.Thm_Formalism_L2_KerInert_K1_hyperbolic_pair_extend
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_56.hex_42.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_expS_add
import Theorems.hex_1d.hex_02.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_subst_expS
import Theorems.hex_cf.hex_53.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_simeqRules
import Theorems.hex_ac.hex_57.Thm_Formalism_InvariantFactorPaths_G7_Top_simeqRules
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_6d.hex_ba.Thm_Formalism_L2_Th1_E_CompatibleChartOperations_mvExp_eq
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_8d.hex_6c.Thm_Formalism_L2_Th1_Top_hypShape
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_60.hex_40.Thm_P2M_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_integral_mul__d725f3beb1b3
import Theorems.hex_49.hex_1c.Thm_P2M_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_integral_subst__564f1f6f92b9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF cob UnrOK IsLawOfLog at1)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp OcC)
variable {l : ℕ} [Fact l.Prime]
variable {l : ℕ} [Fact l.Prime]
local notation "lgC" => lgF ℂ_[l] l
namespace Formalism.L2.KerInert.K1
theorem _root_.solution : HypOfOrth := by
  intro l _ h5 g2 g3 ε s2 hg2 hg3 hε hθ σ hσ F hF hN ι n _ _ _ _ f f' hP be hbe0 hTie Θ hI
  have hl : 2 ≤ l := by omega
  obtain ⟨U0, Φ, hU0, hΦ0, hΦ, hEq⟩ := hypShape l h5 g2 g3 ε s2 hg2 hg3 hε hθ σ hσ F hF hN 1 1 ι n
    (ext1 f) (ext1 f') (hyperbolic_pair_extend hP) _ hI
  rw [inParamK_eq] at hEq
  have hS0 : MvPowerSeries.constantCoeff (sumBe l be : MvPowerSeries (ι ⊕ ι) (K0 l)) = 0 := cc_sumBe hbe0
  have hM0 : MvPowerSeries.constantCoeff
      (MvPowerSeries.map (k0ToC l) (inParam l (sumBe l be : MvPowerSeries (ι ⊕ ι) (K0 l))) : MvPowerSeries (ι ⊕ ι) ℂ_[l]) = 0 := by
    rw [MvPowerSeries.constantCoeff_map, cc_inParam _ hS0, map_zero]
  have hR0 : MvPowerSeries.constantCoeff (MvPowerSeries.subst sideVariable Φ : MvPowerSeries (ι ⊕ ι) ℂ_[l]) = 0 :=
    MvPowerSeries.constantCoeff_subst_eq_zero hasSubst_renS cc_renS hΦ0
  have hsim : Formalism.InvariantFactorPaths.G7.Simeq
      (MvPowerSeries.map (k0ToC l) (inParam l (sumBe l be : MvPowerSeries (ι ⊕ ι) (K0 l))) : MvPowerSeries (ι ⊕ ι) ℂ_[l])
      (MvPowerSeries.subst sideVariable Φ) := by
    have R := Formalism.InvariantFactorPaths.G7.Top.simeqRules ℂ_[l] (Bool × E1 ι)
    have R' := Formalism.InvariantFactorPaths.G7.Top.simeqRules ℂ_[l] (ι ⊕ ι)
    have h1 := R.2.2.2.2 (ι ⊕ ι) _ _ sideVariable cc_renS integral_renS (simeq_sumE (ιr := ι) hTie)
    have h2 := R.2.2.2.2 (ι ⊕ ι) _ _ sideVariable cc_renS integral_renS hΦ
    rw [M_eq]
    exact R'.2.2.1 _ _ _ h1 (R'.2.1 _ _ h2)
  rw [inParamK_eq, MvPowerSeries.subst_mul hasSubst_single_var_log, param_hyp hl, hEq, ← map_inParam, inParam_expS _ hS0,
    map_expS _ (cc_inParam _ hS0), MvPowerSeries.subst_mul hasSubst_renS, mvExp_eq, mvExp_eq,
    Formalism.HermitianLattices.ExpSeriesBivariate.ExpSeriesAddition.subst_expS sideVariable cc_renS (-Φ) (by rw [map_neg, hΦ0, neg_zero])]
  have hneg : MvPowerSeries.subst sideVariable (-Φ) = -(MvPowerSeries.subst sideVariable Φ : MvPowerSeries (ι ⊕ ι) ℂ_[l]) := by
    rw [← MvPowerSeries.coe_substAlgHom hasSubst_renS, map_neg]
  rw [hneg]
  have key : Formalism.HermitianLattices.ExpSeriesBivariate.expS (-(MvPowerSeries.subst sideVariable Φ : MvPowerSeries (ι ⊕ ι) ℂ_[l])) *
        MvPowerSeries.subst sideVariable U0 *
        Formalism.HermitianLattices.ExpSeriesBivariate.expS (MvPowerSeries.map (k0ToC l) (inParam l (sumBe l be : MvPowerSeries (ι ⊕ ι) (K0 l)))) =
      MvPowerSeries.subst sideVariable U0 *
        Formalism.HermitianLattices.ExpSeriesBivariate.expS (MvPowerSeries.map (k0ToC l) (inParam l (sumBe l be : MvPowerSeries (ι ⊕ ι) (K0 l))) -
          MvPowerSeries.subst sideVariable Φ) := by
    rw [sub_eq_add_neg, Formalism.HermitianLattices.ExpSeriesBivariate.ExpSeriesAddition.expS_add _ _ hM0 (by rw [map_neg, hR0, neg_zero])]
    ring
  rw [key]
  intro m
  exact Formalism.InvariantFactorPaths.G7.LogarithmEquivalence.integral_mul' (Formalism.InvariantFactorPaths.G7.LogarithmEquivalence.integral_subst' cc_renS integral_renS hU0) hsim.2 m
end Formalism.L2.KerInert.K1

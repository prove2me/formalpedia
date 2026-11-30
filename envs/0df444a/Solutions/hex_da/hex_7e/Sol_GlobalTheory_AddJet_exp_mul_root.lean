-- Prove2me | solution 1 for GlobalTheory.AddJet.exp_mul_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:30:28.55781+00:00
-- url     : https://prove2.me/submissions/b7496a1e-d8c1-4b38-84fe-19fdada5765c

import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e5.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementB
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_da.hex_2b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstFirstCoboundaryThree
import Definitions.hex_b1.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExponentialSpecification
import Definitions.hex_fc.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ExistsUnitFactorizationBounded
import Definitions.hex_2a.hex_91.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SubstZeroOfConstantCoeff
import Definitions.hex_9a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AddCoordExponentIntegralJetsUnramified
import Theorems.hex_1c.hex_be.Thm_GlobalTheory_AddJet_logSeries_subst_expSeries_variable
import Theorems.hex_ba.hex_cc.Thm_Formalism_L2_Th1_D_FormalExponential_isMul_root
import Theorems.hex_f1.hex_ce.Thm_Formalism_L2_Th1_D_Pair_constantCoeff_inVar_eq_zero
import Theorems.hex_2b.hex_dd.Thm_Formalism_L2_Th1_D_Pair_exp_log
import Theorems.hex_d3.hex_a7.Thm_Formalism_L2_Th1_D_Pair_log_mul
import Theorems.hex_25.hex_ce.Thm_Formalism_L2_Th1_D_exponential_specification


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual addC thetaInZ sumE)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
noncomputable section
open GlobalTheory GlobalTheory.AddJet
open MvPowerSeries Formalism.L2.KerInert.Jet Formalism.L2.Th1.D.Pair
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 cob)
open Formalism.L2.Th1.D (expF IsMul addC)
variable {K : Type} [Field K]
namespace GlobalTheory.AddJet
theorem _root_.solution (l : ℕ) (hl : 2 ≤ l) {ζ : K} (hζ : ζ ^ (l ^ 2 - 1) = 1) {τ : Type} (x : τ) :
    PowerSeries.subst (C ζ * X x : MvPowerSeries τ K) (expF K l) = C ζ * at1 x (expF K l) := by
  have h0 := (Formalism.L2.Th1.D.exponential_specification K l hl).1
  have ha := constantCoeff_inVar_eq_zero x h0
  have hm := Formalism.L2.Th1.D.FormalExponential.isMul_root (K := K) hl hζ
  have hw : PowerSeries.subst (at1 x (expF K l) : MvPowerSeries τ K) (PowerSeries.C ζ * PowerSeries.X) =
      C ζ * at1 x (expF K l) := by
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero ha
    rw [PowerSeries.subst_mul hs, PowerSeries.subst_C, PowerSeries.subst_X hs]
  have hwc : constantCoeff (C ζ * at1 x (expF K l) : MvPowerSeries τ K) = 0 := by
    rw [map_mul, ha, mul_zero]
  have hl2 := log_mul hm ha
  rw [hw, logSeries_subst_expSeries_variable l hl] at hl2
  rw [← hl2, exp_log Formalism.L2.Th1.D.exponential_specification hl hwc]
end GlobalTheory.AddJet

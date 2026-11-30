-- Prove2me | solution 1 for GlobalTheory.AddJet.lgF_deriv_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:59:24.549606+00:00
-- url     : https://prove2.me/submissions/65a8a944-6c16-46a8-b0da-f2c03b90eaa0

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
import Theorems.hex_89.hex_1d.Thm_GlobalTheory_AddJet_norm_natCast_le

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
open MvPowerSeries Formalism.L2.KerInert.Jet
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2)
open Formalism.L2.Th1.D (expF IsMul)
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
namespace GlobalTheory.AddJet
theorem _root_.solution (l : ℕ) (hl : 2 ≤ l) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.derivative K (lgF K l)) ∈ ball K := by
  rw [PowerSeries.coeff_derivative]
  unfold lgF
  rw [PowerSeries.coeff_mk, Finset.sum_mul]
  refine (ball K).sum_mem fun j _ => ?_
  split_ifs with h
  · have hp : (l : K) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    have e : ((n : K) + 1) = (l : K) ^ j * (l : K) ^ j := by
      rw [← pow_add, ← two_mul]
      have h' : ((n + 1 : ℕ) : K) = (((l ^ 2) ^ j : ℕ) : K) := by rw [h]
      push_cast at h'
      rw [h', ← pow_mul]
    rw [e, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hp), one_mul]
    exact (ball K).pow_mem (norm_natCast_le l) j
  · rw [zero_mul]
    exact (ball K).zero_mem
end GlobalTheory.AddJet

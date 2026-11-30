-- Prove2me | solution 1 for Formalism.L2.Th1.D.BrC.coeff_mul_pow_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:12.335036+00:00
-- url     : https://prove2.me/submissions/3bf6f87d-55c5-4b4a-8835-8a6a7a13298d

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_4a.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversal
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_ConstantCoeffVecConsPairEqZero
import Definitions.hex_5f.hex_df.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Closure
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 in3 cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.D.BrC
variable {K : Type} [Field K]
namespace Formalism.L2.Th1.D.BrC
theorem _root_.solution {τ : Type} {x y : MvPowerSeries τ K}
    (hx : MvPowerSeries.constantCoeff x = 0) (hy : MvPowerSeries.constantCoeff y = 0)
    {e : τ →₀ ℕ} {i j : ℕ} (h : e.degree < i ∨ e.degree < j) :
    MvPowerSeries.coeff e (x ^ i * y ^ j) = 0 := by
  apply MvPowerSeries.coeff_of_lt_order
  have hi := MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero i hx
  have hj := MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero j hy
  have hm := MvPowerSeries.le_order_mul (f := x ^ i) (g := y ^ j)
  rcases h with h | h
  · calc (e.degree : ℕ∞) < i := by exact_mod_cast h
      _ ≤ (x ^ i).order := hi
      _ ≤ (x ^ i).order + (y ^ j).order := le_self_add
      _ ≤ _ := hm
  · calc (e.degree : ℕ∞) < j := by exact_mod_cast h
      _ ≤ (y ^ j).order := hj
      _ ≤ (x ^ i).order + (y ^ j).order := le_add_self
      _ ≤ _ := hm
end Formalism.L2.Th1.D.BrC

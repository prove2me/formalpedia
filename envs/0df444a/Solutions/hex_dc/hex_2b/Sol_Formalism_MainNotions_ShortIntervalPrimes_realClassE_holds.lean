-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.realClassE_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:55:25.554875+00:00
-- url     : https://prove2.me/submissions/67bd90f5-a6c6-46f6-8408-864d8e9dbf9d

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Theorems.hex_44.hex_3a.Thm_Formalism_MainNotions_ShortIntervalPrimes_level_dvd_condN
import Theorems.hex_cb.hex_c0.Thm_Formalism_MainNotions_ShortIntervalPrimes_not_sixteen_dvd_of_real
import Theorems.hex_2c.hex_ca.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_floor_div_le
import Theorems.hex_5d.hex_96.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_lip_triv
import Theorems.hex_5d.hex_49.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_sum_vM_le
import Theorems.hex_dc.hex_7f.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_truncC
import Theorems.hex_14.hex_39.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_truncR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes.Br
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Formalism.HermitianLattices.GL2PrimeSums (psum psumR Gchi Gone)
open Formalism.LFunctionChainParameters.ThickSetMeanBounds.AN (truncC truncR sum_vM_le floor_div_le lip_triv)
end Formalism.MainNotions.ShortIntervalPrimes.Br
namespace Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Formalism.HermitianLattices.GL2PrimeSums (psum psumR Gchi Gone)
open Br
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
section ShortIntervalLowerBound
variable (K0 : Type) [Field K0] [NumberField K0]
variable {K0}
end ShortIntervalLowerBound
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
local notation "OQ" => NumberField.RingOfIntegers ℚ
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open NumberField
section Deg2
variable {K0 : Type} [Field K0] [NumberField K0]
end Deg2
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology DirichletCharacter
private theorem dvd_eight_mul_ordCompl {N Q : ℕ} (hQ : Q ≠ 0) (h : N ∣ Q) (h16 : ¬ 2 ^ 4 ∣ N) :
    N ∣ 8 * ordCompl[2] Q := by
  have hN : N ≠ 0 := by rintro rfl; exact hQ (Nat.eq_zero_of_zero_dvd h)
  have h3 : N.factorization 2 ≤ 3 := by
    by_contra hc
    exact h16 ((pow_dvd_pow 2 (by omega)).trans (Nat.ordProj_dvd N 2))
  have h8 : 2 ^ N.factorization 2 ∣ 8 := pow_dvd_pow 2 h3
  calc N = 2 ^ N.factorization 2 * ordCompl[2] N := (Nat.ordProj_mul_ordCompl_eq_self N 2).symm
    _ ∣ 8 * ordCompl[2] Q := mul_dvd_mul h8 (Nat.ordCompl_dvd_ordCompl_of_dvd h 2)
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
end Formalism.MainNotions.ShortIntervalPrimes
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology DirichletCharacter
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution (D : D7) : RealClassE D := by
  intro N _ χ hχ hreal
  by_cases hq : D.host.q ∣ N
  · exact Or.inr (Or.inl hq)
  by_cases hd : D.host.d ∣ N
  · exact Or.inr (Or.inr hd)
  left
  have h1 := level_dvd_condN D χ hχ
  have h2 : N ∣ D.host.QS * D.host.q :=
    ((D.host.hyp.2.1.coprime_iff_not_dvd.2 hd).symm).dvd_of_dvd_mul_right h1
  have h3 : N ∣ D.host.QS := ((D.host.hyp.1.coprime_iff_not_dvd.2 hq).symm).dvd_of_dvd_mul_right h2
  exact dvd_eight_mul_ordCompl D.host.QS_pos.ne' h3 (not_sixteen_dvd_of_real χ hχ.1 hreal)
end Formalism.MainNotions.ShortIntervalPrimes

-- Prove2me | solution 1 for GlobalTheory.KZ.AutoPin.tval_eq_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T16:48:51.058396+00:00
-- url     : https://prove2.me/submissions/24df33e2-d3ec-4476-8f64-768f5e48ef57

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Definitions.hex_b3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRoots
import Theorems.hex_cc.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A0_trunc
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_bf.hex_98.Thm_Formalism_MainNotions_PlaneGram_Slope_trunc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin
namespace GlobalTheory.KZ.AutoPin
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : PowerSeries (Qbar l)) (N : ℕ) (z : Qbar l) :
    tval P N z = (PowerSeries.trunc N P).eval (z - 1) := by
  rw [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range]; rfl
end GlobalTheory.KZ.AutoPin

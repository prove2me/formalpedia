-- Prove2me | solution 1 for GlobalTheory.LcImage.castK_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:58:43.77119+00:00
-- url     : https://prove2.me/submissions/ecff3e82-2040-4b14-bc39-89b2be897e78

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_3f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroSmulMemMapOfAevalMulEqZero
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConnectionSemisimpleEigenvaluesStatement
import Definitions.hex_e6.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentOperatorPreservesLatticeStatement
import Definitions.hex_0c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentMonodromyImageValuation
import Theorems.hex_f9.hex_5e.Thm_GlobalTheory_LcImage_eval_zero_polyR_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.LcImage
open GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
  {η H : ℕ} (D : BKDat O K l e a ι η H)
namespace GlobalTheory.LcImage
theorem _root_.solution (U : Finset ℤ) : ((((polyR l e U η).eval 0 : ℤ)) : K) ≠ 0 := by
  have hr := eval_zero_polyR_ne_zero (Fact.out : l.Prime).ne_zero (NeZero.ne e) U η
  rw [← map_intCast (algebraMap ℚ_[l] K)]
  exact (map_ne_zero _).2 (Int.cast_ne_zero.2 hr)
end GlobalTheory.LcImage

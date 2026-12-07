-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.Horiz.isUnit_uhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:41.964096+00:00
-- url     : https://prove2.me/submissions/f7242fa8-1be3-456a-9f87-49f5f9be5fd4

import Mathlib
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
variable (O K l e)
namespace GlobalTheory.BKGal.JumpDR.Horiz
theorem _root_.solution : IsUnit (uhat O K l e) := by
  have h1 : AhatEq.equivAhat O K l e (C (AdjoinRoot.root _) + X) = uhat O K l e := by
    have := AhatEq.toAhat_taylor O K l e Polynomial.X
    rw [AhatEq.taylor, AhatEq.incl, Polynomial.aeval_X, Polynomial.aeval_X] at this
    exact this
  rw [← h1]
  refine IsUnit.map _ ?_
  rw [isUnit_iff_constantCoeff, map_add, constantCoeff_C, constantCoeff_X, add_zero]
  have h2 : (AdjoinRoot.root (Polynomial.X ^ e + Polynomial.C (l : K))) ^ e =
      algebraMap K _ (-(l : K)) := by
    have := AdjoinRoot.mk_self (f := Polynomial.X ^ e + Polynomial.C (l : K))
    rw [map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at this
    rw [map_neg, eq_neg_iff_add_eq_zero]
    exact this
  refine (isUnit_pow_iff (NeZero.ne e)).1 ?_
  rw [h2]
  exact IsUnit.map _ (IsUnit.mk0 _ (neg_ne_zero.2 (l_ne_zero l)))
end GlobalTheory.BKGal.JumpDR.Horiz

-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.jacobian_mul_log_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:19:31.258833+00:00
-- url     : https://prove2.me/submissions/9020eb39-9940-47e8-8b41-241de391b05d

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Theorems.hex_89.hex_33.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_z0P0
import Theorems.hex_57.hex_d4.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_JL_JF
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_13.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sum
import Theorems.hex_ac.hex_76.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_zero
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
theorem _root_.solution {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd) (k i : Fin dd) :
    ∑ m, J2 Y.B.G k m * logJacobianTwoPoints Y m i = if k = i then 1 else 0 := by
  have h1 : JF Y.B.G * Jac Y.lg = 1 := mul_eq_one_comm.1 (JL_JF Y)
  have h := congrFun (congrFun h1 k) i
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have h2 := congrArg (ev ![(P0 : Pt C 2 dd)]) h
  rw [ev_sum (z0_1 _ z0P0)] at h2
  simp only [ev_mul (z0_1 _ z0P0)] at h2
  unfold J2 logJacobianTwoPoints
  rw [h2]
  split_ifs
  · exact ev_one _
  · exact ev_zero (z0_1 _ z0P0)
end Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation

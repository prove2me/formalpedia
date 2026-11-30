-- Prove2me | solution 1 for Formalism.L2.Th1.B.GCob.wadd_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:51:44.095253+00:00
-- url     : https://prove2.me/submissions/cbfdc268-27bb-44f1-b7b6-d72dad8ad379

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Theorems.hex_b2.hex_c6.Thm_Formalism_L2_Th1_B_GCob_hsL
import Theorems.hex_f9.hex_2f.Thm_Formalism_L2_Th1_B_GCob_subst_log_at_variable
import Theorems.hex_f7.hex_2d.Thm_Formalism_L2_Th1_B_GCob_sub_atS
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.GCob
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob)
variable {K : Type} [Field K] [CharZero K]
namespace Formalism.L2.Th1.B.GCob
theorem _root_.solution {kap : K} {w l : PowerSeries K} {F : MvPowerSeries (Fin 2) K}
    (hl : PowerSeries.constantCoeff l = 0) (hF : MvPowerSeries.constantCoeff F = 0)
    (hFl : PowerSeries.subst F l = at1 0 l + at1 1 l)
    (h : 4 * at1 0 w * at1 1 w * (1 - MvPowerSeries.C kap * at1 0 w * at1 1 w) ^ 2 * atS w =
      (at1 0 w * at1 1 (dz w) + at1 1 w * at1 0 (dz w)) ^ 2) :
    4 * at1 0 (PowerSeries.subst l w) * at1 1 (PowerSeries.subst l w) *
        (1 - MvPowerSeries.C kap * at1 0 (PowerSeries.subst l w) *
          at1 1 (PowerSeries.subst l w)) ^ 2 * PowerSeries.subst F (PowerSeries.subst l w) =
      (at1 0 (PowerSeries.subst l w) * at1 1 (PowerSeries.subst l (dz w)) +
        at1 1 (PowerSeries.subst l w) * at1 0 (PowerSeries.subst l (dz w))) ^ 2 := by
  have hb := hsL hl
  have e := congrArg (MvPowerSeries.subst ![at1 (0 : Fin 2) l, at1 1 l]) h
  rw [← MvPowerSeries.coe_substAlgHom hb] at e
  simp only [map_sub, map_mul, map_one, map_pow, map_add, map_ofNat] at e
  rw [MvPowerSeries.coe_substAlgHom hb, MvPowerSeries.subst_C] at e
  simp only [subst_log_at_variable _ _ hl, sub_atS _ hl hF hFl] at e
  exact e
end Formalism.L2.Th1.B.GCob

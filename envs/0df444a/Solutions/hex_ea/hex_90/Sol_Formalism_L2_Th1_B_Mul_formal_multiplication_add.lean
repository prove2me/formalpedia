-- Prove2me | solution 1 for Formalism.L2.Th1.B.Mul.formal_multiplication_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T07:13:36.552414+00:00
-- url     : https://prove2.me/submissions/f64ff6b2-98ad-48bb-a7df-6adbb73575e5

import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_80.hex_1f.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementC
import Definitions.hex_89.hex_40.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_MultiplicationBiadditiveHolds
import Theorems.hex_cf.hex_7c.Thm_Formalism_L2_Th1_B_Mul_mulN_spec
import Theorems.hex_5a.hex_e7.Thm_Formalism_L2_Th1_B_Mul_mulN_add
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_76.hex_13.Thm_Formalism_G_LogP_hs3
import Theorems.hex_76.hex_5f.Thm_Formalism_G_LogP_psubst_subst
import Theorems.hex_07.hex_6a.Thm_Formalism_G_LogP_subst2_subst
import Theorems.hex_08.hex_fc.Thm_Formalism_InvariantFactorPaths_G7_equivalence_rules
import Theorems.hex_19.hex_1f.Thm_P2M_Formalism_G_LogP_subst_zero__b4a287294211


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Mul
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 in3 swap2 DivAB equivalence_rules)
open Formalism.G.LogP (hs2 hs3 subst2_subst psubst_subst subst_zero')
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] {ι : Type}
namespace Formalism.L2.Th1.B.Mul
theorem _root_.solution {F : MvPowerSeries (Fin 2) K} {l : PowerSeries K} (h : LawLog F l) (n m : ℤ)
    (x : ι) :
    MvPowerSeries.subst ![at1 x (mulN h n), at1 x (mulN h m)] F = at1 x (mulN h (n + m)) := by
  rw [← mulN_add h n m]
  exact (subst2_subst F (mulN_spec h n).1 (mulN_spec h m).1
    (PowerSeries.HasSubst.X x).const).symm
end Formalism.L2.Th1.B.Mul

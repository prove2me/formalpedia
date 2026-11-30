-- Prove2me | solution 1 for Formalism.L2.Th1.B.GCob.sub_atS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:32:28.688374+00:00
-- url     : https://prove2.me/submissions/d81d2271-901e-4454-8238-48c5e795663e

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Theorems.hex_b2.hex_c6.Thm_Formalism_L2_Th1_B_GCob_hsL
import Theorems.hex_4d.hex_9f.Thm_Formalism_L2_Th1_B_ParO_subst_atS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.GCob
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob)
variable {K : Type} [Field K] [CharZero K]
namespace Formalism.L2.Th1.B.GCob
theorem _root_.solution (f : PowerSeries K) {l : PowerSeries K} {F : MvPowerSeries (Fin 2) K}
    (hl : PowerSeries.constantCoeff l = 0) (hF : MvPowerSeries.constantCoeff F = 0)
    (hFl : PowerSeries.subst F l = at1 0 l + at1 1 l) :
    MvPowerSeries.subst ![at1 (0 : Fin 2) l, at1 1 l] (atS f) =
      PowerSeries.subst F (PowerSeries.subst l f) := by
  rw [ParO.subst_atS f (hsL hl), PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero' hl) (PowerSeries.HasSubst.of_constantCoeff_zero hF),
    hFl]
  rfl
end Formalism.L2.Th1.B.GCob

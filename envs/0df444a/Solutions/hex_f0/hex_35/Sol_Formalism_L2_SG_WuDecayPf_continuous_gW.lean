-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.continuous_gW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:26.070964+00:00
-- url     : https://prove2.me/submissions/71b42d2a-c03a-49bc-acd5-c6e4f52b016d

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_75.hex_2a.Thm_Formalism_L2_SG_WuDecayPf_continuous_uMat
import Theorems.hex_4d.hex_58.Thm_Formalism_L2_SG_WuDecayPf_continuous_opn
import Theorems.hex_a2.hex_5f.Thm_Formalism_L2_SG_WuDecayPf_weight_exponent_nonneg
import Theorems.hex_22.hex_c9.Thm_Formalism_L2_SG_WuDecayPf_continuous_coefV
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution (v : InfinitePlace X.B.I.F) : Continuous (gW X v) := by
  unfold gW
  exact (continuous_coefV X v).norm.mul
    ((Real.continuous_rpow_const (weight_exponent_nonneg X)).comp (continuous_opn.comp continuous_uMat))
end Formalism.L2.SG.WuDecayPf

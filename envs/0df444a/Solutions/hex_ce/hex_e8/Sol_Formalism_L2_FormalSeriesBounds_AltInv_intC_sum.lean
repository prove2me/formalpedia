-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.AltInv.intC_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T00:33:37.404807+00:00
-- url     : https://prove2.me/submissions/5ba587d4-b607-4037-8d12-48036b563165

import Mathlib
import Definitions.hex_b2.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_AltInv
import Theorems.hex_30.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_AltInv_intC_zero
import Theorems.hex_a5.hex_89.Thm_Formalism_L2_FormalSeriesBounds_AltInv_intC_add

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
open Classical
open MvPowerSeries
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.AltInv
variable {C : Type*} [Field C] (v : AddValuation C (WithTop ℝ))
variable {v}
namespace Formalism.L2.FormalSeriesBounds.AltInv
theorem _root_.solution {ι : Type*} (s : Finset ι) {f : ι → C} (h : ∀ i ∈ s, IntC v (f i)) :
    IntC v (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (IntC v) (fun _ _ => intC_add) intC_zero h
end Formalism.L2.FormalSeriesBounds.AltInv

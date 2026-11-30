-- Prove2me | solution 1 for PI.FRS.fvec_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:50:56.228477+00:00
-- url     : https://prove2.me/submissions/1fd35e9b-f82f-48b5-81c3-dde0779d16ff

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame
import Theorems.hex_e4.hex_22.Thm_PI_FRS_hT_X_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.FRS
theorem _root_.solution (F : FlagG S r T) (hT0 : T ≠ 0) : LinearIndependent E F.fvec := by
  rw [FlagG.fvec, linearIndependent_fin_snoc]
  refine ⟨F.e_indep, fun hz => hT0 ?_⟩
  have h1 := hT_X_alt F hz
  rw [F.z_norm] at h1
  exact neg_eq_zero.1 h1
end PI.FRS

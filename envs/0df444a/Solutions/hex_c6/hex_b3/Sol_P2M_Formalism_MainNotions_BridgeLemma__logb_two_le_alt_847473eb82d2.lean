-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__logb_two_le_alt_847473eb82d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:04:16.152449+00:00
-- url     : https://prove2.me/submissions/5b50705f-c39d-495c-bdc2-f5069d93215d

import Definitions.hex_a0.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericCountAllConstants
import Definitions.hex_2a.hex_47.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenericAdmissibleAllConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma Formalism.HermitianLatticeCounting
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (x : ℝ) (hx : 1 ≤ x) : 0 ≤ Real.logb 2 x ∧ Real.logb 2 x ≤ 3 / 2 * Real.log x := by
  refine ⟨Real.logb_nonneg one_lt_two hx, ?_⟩
  have h2 := Real.log_two_gt_d9
  have hl := Real.log_nonneg hx
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith
end Formalism.MainNotions.BridgeLemma₂

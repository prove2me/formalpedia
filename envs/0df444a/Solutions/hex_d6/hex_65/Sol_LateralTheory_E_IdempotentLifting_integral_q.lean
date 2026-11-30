-- Prove2me | solution 1 for LateralTheory.E.IdempotentLifting.integral_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:37:53.072131+00:00
-- url     : https://prove2.me/submissions/a452209f-6e22-482a-a83b-41bf46775e79

import Definitions.hex_d3.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePf
import Definitions.hex_89.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_IdemLiftOf
import Theorems.hex_26.hex_7b.Thm_LateralTheory_E_IdempotentLifting_monic_q

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.FMrangePf
open LateralTheory LateralTheory.E LateralTheory.E.IdempotentLifting
namespace LateralTheory.E.IdempotentLifting
theorem _root_.solution : (algebraMap ℤ Aq).IsIntegral := by
  have := monic_q.finite_adjoinRoot
  exact fun x => Algebra.IsIntegral.isIntegral x
end LateralTheory.E.IdempotentLifting

-- Prove2me | solution 1 for LateralTheory.EtaleTrace.H0LimitCoherence.toZModPow_toZl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:19.61741+00:00
-- url     : https://prove2.me/submissions/a60d1cd1-1478-4387-970e-80409f6d8212

import Definitions.hex_ea.hex_91.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointAndSections
import Definitions.hex_e3.hex_5f.Def_Development_EtaleCohomology_EtaleTrace_H0LimitCoherence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.H0LimitCoherence
open LateralTheory.EtaleTrace
variable (l : ℕ) [Fact l.Prime]
namespace LateralTheory.EtaleTrace.H0LimitCoherence
theorem _root_.solution (x : Coh l) (m : ℕ) : PadicInt.toZModPow m (toZl l x) = x.1 m :=
  RingHom.congr_fun (PadicInt.lift_spec _ m) x
end LateralTheory.EtaleTrace.H0LimitCoherence

-- Prove2me | solution 1 for PositivityTheory.ThKF.ex_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:14:50.059521+00:00
-- url     : https://prove2.me/submissions/eb51d86f-787a-4f9b-8df4-7f928739b026

import Definitions.hex_12.hex_e5.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_SpanOrbitStab
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_f0.hex_40.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_RadOfZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped InnerProductSpace
open Abs
variable {Q : Type} [AddCommGroup Q] [Module ℂ Q] (β : Q →ₗ⋆[ℂ] Q →ₗ[ℂ] ℂ)
namespace PositivityTheory.ThKF
theorem _root_.solution (A : Module.End ℂ Q) (h : ∀ x, β x = 0 → β (A x) = 0) :
    ∃ A' : Module.End ℂ (QR β), ∀ x, A' (mkR β x) = mkR β (A x) :=
  ⟨(LinearMap.ker β).mapQ (LinearMap.ker β) A fun x hx => h x hx, fun _ => rfl⟩
end PositivityTheory.ThKF

-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_d__sub_142c201efeec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:42:29.723282+00:00
-- url     : https://prove2.me/submissions/ba20c77e-6724-4288-85f8-0de71b7f69c9

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
theorem _root_.solution (a b : ZMod n → V) : L.dφ (a - b) = L.dφ a - L.dφ b := by
  funext i
  simp only [Lat.dφ, map_sub, Pi.sub_apply]
  abel
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts

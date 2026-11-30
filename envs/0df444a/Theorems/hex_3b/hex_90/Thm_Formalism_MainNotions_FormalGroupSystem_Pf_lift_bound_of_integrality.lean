-- Prove2me | Theorems.hex_3b.hex_90.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_lift_bound_of_integrality
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.lift_bound_of_integrality
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:26:55.579492+00:00
-- url     : https://prove2.me/theorems/3b900ad1-56e2-5ce2-a9c6-f8ba5c4b06bc
-- title:
--   Pf: lift bound of integrality
-- statement:
--   The Pf construction uses the lift bound of integrality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LiftBoundOfIntegrality.lean#L103-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/LiftBoundOfIntegrality.lean#L103-L174

import Definitions.hex_2b.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_YEPEComm
import Definitions.hex_f0.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LiftBoundOfIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.lift_bound_of_integrality (D : Formalism.BasicNotions.D7) {Y : Pend X} (hfr : IsFractionRing X.G.O X.G.Kf) (hp : (p : X.G.Kf) ≠ 0)
    (hL : LinD X) (hF : FormB X Y) (hE : EntCondition X Y) (h4 : Conclusion4 D X)
    (hy : ∀ v, ∀ F ∈ X.Int 0, X.yv v F ∈ X.Int 0) : LowTermBound D X Y := by sorry

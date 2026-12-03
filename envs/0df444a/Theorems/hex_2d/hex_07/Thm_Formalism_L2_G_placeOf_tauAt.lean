-- Prove2me | Theorems.hex_2d.hex_07.Thm_Formalism_L2_G_placeOf_tauAt
-- name    : Formalism.L2.G.placeOf_tauAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:33:13.353729+00:00
-- url     : https://prove2.me/theorems/2d07404f-4fa2-5dcb-9f26-9110f6036ed8
-- title:
--   G: place Of tau At
-- statement:
--   The G construction uses the place Of tau At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ExtWEx.lean#L147-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ExtWEx.lean#L147-L148

import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_b2.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G IsLocalRing IntermediateField NumberField IsDedekindDomain
variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {LL : Type} [Field LL] [NumberField LL]

theorem Formalism.L2.G.placeOf_tauAt (w : HeightOneSpectrum (𝓞 LL)) (hw : (p : 𝓞 LL) ∈ w.asIdeal) :
    placeOf (tauAt p n w hw) = w := by sorry

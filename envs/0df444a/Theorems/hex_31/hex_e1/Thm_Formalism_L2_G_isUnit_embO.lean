-- Prove2me | Theorems.hex_31.hex_e1.Thm_Formalism_L2_G_isUnit_embO
-- name    : Formalism.L2.G.isUnit_embO
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:26:57.604125+00:00
-- url     : https://prove2.me/theorems/31e181c0-7cce-4f74-9edd-7b28917de1d3
-- title:
--   G: is Unit emb O
-- statement:
--   The G construction uses the is Unit emb O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/CharZeroWittQuadratic.lean#L164-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/CharZeroWittQuadratic.lean#L164-L166

import Definitions.hex_55.hex_25.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_GoodRingWittExtension
import Definitions.hex_4a.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IsLocalRingOfComplete
import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSubPlacesConst
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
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
open Formalism.MainNotions.G Formalism.BasicNotions.Examples₂ IsLocalRing IntermediateField
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
open NumberField IsDedekindDomain
variable {p n} {LL : Type} [Field LL] [NumberField LL] (τ : LL →+* Om p n)

theorem Formalism.L2.G.isUnit_embO {d : 𝓞 LL} (hd : d ∉ placeIdeal τ) : IsUnit (embO τ d) := by sorry

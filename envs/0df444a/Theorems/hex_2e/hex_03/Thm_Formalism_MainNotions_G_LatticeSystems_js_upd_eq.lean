-- Prove2me | Theorems.hex_2e.hex_03.Thm_Formalism_MainNotions_G_LatticeSystems_js_upd_eq
-- name    : Formalism.MainNotions.G.LatticeSystems.js_upd_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:28.658954+00:00
-- url     : https://prove2.me/theorems/2e03f42e-ca64-5227-9bdd-5d009ca8d696
-- title:
--   Lattice Systems: js upd eq
-- statement:
--   The Lattice Systems construction uses the js upd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3304-L3305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3304-L3305

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.js_upd_eq (G : GAtP p) (L : G.P.Tup) (v : Fin G.P.nV) : upd G L v (L v) = L := by sorry

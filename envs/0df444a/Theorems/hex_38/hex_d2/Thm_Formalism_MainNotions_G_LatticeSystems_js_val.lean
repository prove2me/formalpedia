-- Prove2me | Theorems.hex_38.hex_d2.Thm_Formalism_MainNotions_G_LatticeSystems_js_val
-- name    : Formalism.MainNotions.G.LatticeSystems.js_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:31.35204+00:00
-- url     : https://prove2.me/theorems/38d2fb68-16d2-5253-a756-b4fe8dcfbded
-- title:
--   Lattice Systems: js val
-- statement:
--   The Lattice Systems construction uses the js val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3322-L3337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3322-L3337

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

theorem Formalism.MainNotions.G.LatticeSystems.js_val (G : GAtP p) (t : Fin G.P.nV → ℕ) (B : Finset (Fin G.P.nV)) (v : Fin G.P.nV) (hv : v ∈ B)
    (L : G.P.Tup) (L'' : Lat G v) (hE : IsEdge p (G.P.n' v) G.P.r ⟨L'', L v⟩) (ξ : G.P.Xsp)
    (h : ξ ∈ sysOf G t (Function.update (vertexLabel B) v Slot.ball) (upd G L v L'')) :
    ((p : G.Kf) ^ G.P.ArV v) • ξ ∈ sysOf G t (vertexLabel B) L := by sorry

-- Prove2me | Theorems.hex_31.hex_65.Thm_Formalism_MainNotions_G_LatticeSystems_js_div
-- name    : Formalism.MainNotions.G.LatticeSystems.js_div
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:24.270634+00:00
-- url     : https://prove2.me/theorems/31654160-ae72-51e5-8cf5-5537fc82b1fe
-- title:
--   Lattice Systems: js div
-- statement:
--   The Lattice Systems construction uses the js div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3238-L3268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3238-L3268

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

theorem Formalism.MainNotions.G.LatticeSystems.js_div (G : GAtP p) (v0 : Fin G.P.nV) (T : G.P.Tup → Submodule G.O G.P.Xsp) (E : ℕ) (W : G.Fn)
    (hW : W ∈ G.funMod T)
    (hpt : ∀ i L, G.P.IsLatTup L → W i L ∈ sc G ((p : G.O) ^ E) (T L)) :
    W ∈ sc G ((p : G.O) ^ E) (G.funMod T) := by sorry

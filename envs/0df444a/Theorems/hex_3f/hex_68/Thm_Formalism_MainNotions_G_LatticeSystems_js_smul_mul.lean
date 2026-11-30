-- Prove2me | Theorems.hex_3f.hex_68.Thm_Formalism_MainNotions_G_LatticeSystems_js_smul_mul
-- name    : Formalism.MainNotions.G.LatticeSystems.js_smul_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:27.389438+00:00
-- url     : https://prove2.me/theorems/3f6894d2-ea95-594a-bbd3-d3170e02fd1b
-- title:
--   Lattice Systems: js smul mul
-- statement:
--   The Lattice Systems construction uses the js smul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3270-L3279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3270-L3279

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

theorem Formalism.MainNotions.G.LatticeSystems.js_smul_mul (G : GAtP p) (i : G.comp) (a b : (G.lev i).Γ) (L : G.P.Tup) :
    (G.lev i).smul (a * b) L = (G.lev i).smul a ((G.lev i).smul b L) := by sorry

-- Prove2me | Theorems.hex_0b.hex_b1.Thm_Formalism_MainNotions_G_LatticeSystems_ja_val
-- name    : Formalism.MainNotions.G.LatticeSystems.ja_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:46:49.147247+00:00
-- url     : https://prove2.me/theorems/0bb11232-3e3e-5350-9443-71ea6a014119
-- title:
--   Lattice Systems: ja val
-- statement:
--   The Lattice Systems construction uses the ja val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4246-L4250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4246-L4250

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

theorem Formalism.MainNotions.G.LatticeSystems.ja_val (G : GAtP p) (Hv : G.P.Tup → Submodule G.O G.P.Xsp) {F : G.Fn} (hF : F ∈ G.funMod Hv)
    (i : G.comp) (L : G.P.Tup) (hL : G.P.IsLatTup L) : F i L ∈ Hv L := by sorry

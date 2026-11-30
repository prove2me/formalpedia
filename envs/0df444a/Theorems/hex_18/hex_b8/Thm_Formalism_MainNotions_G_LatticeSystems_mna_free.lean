-- Prove2me | Theorems.hex_18.hex_b8.Thm_Formalism_MainNotions_G_LatticeSystems_mna_free
-- name    : Formalism.MainNotions.G.LatticeSystems.mna_free
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:48:12.785304+00:00
-- url     : https://prove2.me/theorems/18b8a19f-a45f-5919-b00a-c8c0903c8301
-- title:
--   Lattice Systems: mna free
-- statement:
--   The Lattice Systems construction uses the mna free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2354-L2361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2354-L2361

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.mna_free (G : GAtP p) (v : Fin G.P.nV) [Module.Finite G.O G.Mna] : Module.Free G.O G.Mna := by sorry

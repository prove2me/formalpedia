-- Prove2me | Theorems.hex_06.hex_3a.Thm_Formalism_L2_G_Cmp_ratTup_of_weak
-- name    : Formalism.L2.G.Cmp.ratTup_of_weak
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:25:41.919274+00:00
-- url     : https://prove2.me/theorems/063ab0e3-f8cb-5649-bbca-80fab2696286
-- title:
--   Cmp: rat Tup of weak
-- statement:
--   The Cmp construction uses the rat Tup of weak property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanOfWeak.lean#L101-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MRatSpanOfWeak.lean#L101-L126

import Definitions.hex_3a.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfE
import Definitions.hex_82.hex_73.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfWeak
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} (G : GAtP p) {E : Type} [Field E] (iw : ∀ v : Fin G.P.nV, E →+* G.P.Qq v)

theorem Formalism.L2.G.Cmp.ratTup_of_weak (h : WeakApprox G iw) : RatTup G iw := by sorry

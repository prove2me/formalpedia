-- Prove2me | Theorems.hex_1e.hex_6b.Thm_Formalism_L2_G_Pend_stab_fin
-- name    : Formalism.L2.G.Pend.stab_fin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:26:46.581296+00:00
-- url     : https://prove2.me/theorems/1e6bf001-e5e6-56a1-a51e-cac4dcfe7e0e
-- title:
--   Pend: stab fin
-- statement:
--   The Pend construction uses the stab fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean#L238-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/WeightUpdateAtPlace.lean#L238-L242

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0b.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkLatTupUpdate
import Definitions.hex_50.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WeightUpdateAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.L2.G.Pend.stab_fin (h : FinStab X.Lv) : ∀ j (La : X.Lt j), (X.Pj j).IsLatTup La.2 → 0 < X.stab j La := by sorry

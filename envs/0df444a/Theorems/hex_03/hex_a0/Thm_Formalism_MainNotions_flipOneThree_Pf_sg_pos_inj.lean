-- Prove2me | Theorems.hex_03.hex_a0.Thm_Formalism_MainNotions_flipOneThree_Pf_sg_pos_inj
-- name    : Formalism.MainNotions.flipOneThree.Pf.sg_pos_inj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:04:02.261472+00:00
-- url     : https://prove2.me/theorems/03a01c51-e8ef-5797-a3fb-38a80db41bc4
-- title:
--   Pf: sg pos inj
-- statement:
--   The Pf construction uses the sg pos inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SgSegUnique.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SgSegUnique.lean#L50-L55

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.TopChoiceBounds
variable {n' : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.sg_pos_inj (TT : Finset (Fin n')) (j : Fin (numSeg TT)) : Function.Injective (segPos TT j) := by sorry

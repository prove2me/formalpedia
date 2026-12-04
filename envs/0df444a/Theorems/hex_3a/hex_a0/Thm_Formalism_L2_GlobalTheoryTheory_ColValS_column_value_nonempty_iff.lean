-- Prove2me | Theorems.hex_3a.hex_a0.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_column_value_nonempty_iff
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.column_value_nonempty_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:35:36.431281+00:00
-- url     : https://prove2.me/theorems/3aa08074-92ee-5694-ba9f-cd36f66e483d
-- title:
--   Col Val S: column value nonempty iff
-- statement:
--   The Col Val S construction uses the column value nonempty iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColValS.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColValS.lean#L49-L52

import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_4a.hex_e2.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkGLOBAL7Tied4
import Definitions.hex_93.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_ColValS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree Formalism.MainNotions.GlobalTheoryTheory.Inhab

theorem Formalism.L2.GlobalTheoryTheory.ColValS.column_value_nonempty_iff (D : D7) (u : D.what₂.Word) :
    Nonempty (ColVal D u) ↔ ∃ B : ColBase D u, ColTieW B := by sorry

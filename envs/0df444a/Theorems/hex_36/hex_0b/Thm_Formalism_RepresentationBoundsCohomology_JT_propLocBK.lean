-- Prove2me | Theorems.hex_36.hex_0b.Thm_Formalism_RepresentationBoundsCohomology_JT_propLocBK
-- name    : Formalism.RepresentationBoundsCohomology.JT.propLocBK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:15:54.574619+00:00
-- url     : https://prove2.me/theorems/360b3003-d27d-5ba0-8bf2-bb67fd8a8d18
-- title:
--   JT: prop Loc BK
-- statement:
--   The JT construction uses the prop Loc BK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/PropLocBK.lean#L118-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/PropLocBK.lean#L118-L123

import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_fd.hex_3c.Def_Formalism_WachLatticeTwists_HodgeTateChains_CorrectedHypothesisWConsequences
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_56.hex_9a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocBK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic

theorem Formalism.RepresentationBoundsCohomology.JT.propLocBK : StatPropLocBK := by sorry

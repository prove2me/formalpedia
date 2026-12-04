-- Prove2me | Theorems.hex_00.hex_f7.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clsTie_of_frames
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsTie_of_frames
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:40.714423+00:00
-- url     : https://prove2.me/theorems/00f772e0-01b3-5020-93fa-664a23c52a34
-- title:
--   Trace Integrality: cls Tie of frames
-- statement:
--   The Trace Integrality construction uses the cls Tie of frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieAll.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieAll.lean#L20-L22

import Definitions.hex_4c.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieP
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsTie_of_frames {D : D7} (X : Formalism.L2.Herm.FullTied D) (u : D.what₂.Word)
    (hF : ∀ i ≤ D.R.m, FramesStep D u i) (hP : FramesP X u) : Formalism.MainNotions.flipTwoThree.ClsTie D u := by sorry

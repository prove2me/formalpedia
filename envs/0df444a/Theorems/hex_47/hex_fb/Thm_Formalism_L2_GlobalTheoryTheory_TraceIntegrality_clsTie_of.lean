-- Prove2me | Theorems.hex_47.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clsTie_of
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsTie_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:24:08.173689+00:00
-- url     : https://prove2.me/theorems/47fb213e-1acc-57d2-9d7a-edb503af227d
-- title:
--   Trace Integrality: cls Tie of
-- statement:
--   The Trace Integrality construction uses the cls Tie of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTie.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTie.lean#L32-L34

import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
import Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
import Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep
import Definitions.hex_f5.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTie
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsTie_of {D : D7} (X : Formalism.L2.Herm.FullTied D) (u : D.what₂.Word)
    (hF : ∀ i ≤ D.R.m, FramesStep D u i) (hP : ClauseP D u) : Formalism.MainNotions.flipTwoThree.ClsTie D u := by sorry

-- Prove2me | Theorems.hex_11.hex_2a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clsLat_index
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsLat_index
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:33.050382+00:00
-- url     : https://prove2.me/theorems/112a3fad-3e8a-50fb-82d4-efcf9a1aca2e
-- title:
--   Trace Integrality: cls Lat index
-- statement:
--   The Trace Integrality construction uses the cls Lat index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieIdx.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieIdx.lean#L39-L44

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_f9.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieIdx
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsLat_index {D : D7} (X : Formalism.L2.Herm.FullTied D) (u : D.what₂.Word) (i : ℕ) (hi : i ≤ D.R.m)
    (c : (D.mem u).C.cls i) :
    (D.clsLat u i c).toAddSubgroup.relIndex (Formalism.MainNotions.flipTwoThree.dualSub (D.sp.X i) (D.clsLat u i c)) =
      Formalism.MainNotions.flipTwoThree.Tu D u ^ (2 * D.R.f) := by sorry

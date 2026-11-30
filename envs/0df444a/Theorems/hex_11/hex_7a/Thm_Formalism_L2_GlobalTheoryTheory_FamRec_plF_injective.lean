-- Prove2me | Theorems.hex_11.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plF_injective
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.plF_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:42:50.580389+00:00
-- url     : https://prove2.me/theorems/117a2466-0cd6-58a8-9962-df54843c55a8
-- title:
--   Fam Rec: pl F injective
-- statement:
--   The Fam Rec construction uses the pl F injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L42-L43

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters

theorem Formalism.L2.GlobalTheoryTheory.FamRec.plF_injective (D : D7) : Function.Injective (plF D) := by sorry

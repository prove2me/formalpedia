-- Prove2me | Theorems.hex_0a.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_gainD_off
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.gainD_off
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:52:16.890118+00:00
-- url     : https://prove2.me/theorems/0a167e9f-87d8-44ea-b014-ef37db098854
-- title:
--   Fam Rec: gain D off
-- statement:
--   The Fam Rec construction uses the gain D off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L99-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L99-L103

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
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.gainD_off (j : ℕ) {w : D.what₂.places.Pl} (hw : w ∉ L.supp) : L.gainD j w = 0 := by sorry

-- Prove2me | Theorems.hex_11.hex_ae.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_not_supp_of_not_mem
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.not_supp_of_not_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:51:22.972686+00:00
-- url     : https://prove2.me/theorems/11ae6873-bc63-49bd-95e7-80d4376a5086
-- title:
--   Fam Rec: not supp of not mem
-- statement:
--   The Fam Rec construction uses the not supp of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L75-L76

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.not_supp_of_not_mem {z : slopeLatticeData.FinPl D.what₂.LL} (hz : z ∉ SOf L) : plB D z ∉ L.supp := by sorry

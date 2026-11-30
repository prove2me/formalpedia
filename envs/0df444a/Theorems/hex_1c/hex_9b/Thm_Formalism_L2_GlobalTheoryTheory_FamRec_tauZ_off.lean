-- Prove2me | Theorems.hex_1c.hex_9b.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_off
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.tauZ_off
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:19:49.432202+00:00
-- url     : https://prove2.me/theorems/1c9b0866-5f5a-5b1b-a2b6-38329dbdbda6
-- title:
--   Fam Rec: tau Z off
-- statement:
--   The Fam Rec construction uses the tau Z off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L847-L849
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L847-L849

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
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.tauZ_off {z : slopeLatticeData.FinPl D.what₂.LL} (hz : z ∉ SOf L) : tauZ L z = 0 := by sorry

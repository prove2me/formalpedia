-- Prove2me | Theorems.hex_0b.hex_fd.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauR_eq
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.tauR_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:14:47.8013+00:00
-- url     : https://prove2.me/theorems/0bfd8c88-bc92-5c28-b31b-dce5cf309a38
-- title:
--   Fam Rec: tau R eq
-- statement:
--   The Fam Rec construction uses the tau R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L989-L992
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L989-L992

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
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
variable (m : ℕ) (A : Mx D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.tauR_eq (z : slopeLatticeData.FinPl D.what₂.LL) :
    (famOf L m A).tauR z = (⌊DV.ur D (plB D z) (L.tau (plB D z))⌋ : ℝ) / (D.what₂.places.ramIdx (plB D z) : ℝ) := by sorry

-- Prove2me | Theorems.hex_23.hex_cd.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sign_weight_le
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.sign_weight_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:34:03.954141+00:00
-- url     : https://prove2.me/theorems/23cdfbca-fcc6-4a8a-a1bf-295fde0b8b41
-- title:
--   Fam Rec: sign weight le
-- statement:
--   The Fam Rec construction uses the sign weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L890-L895
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L890-L895

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.sign_weight_le (hm : D.R.m = m) (u : D.what₂.Word) (z : slopeLatticeData.FinPl D.what₂.LL) :
    ((sgZ L u z : ℤ) : ℝ) / LChain2.ramE z ≤ (famOf L m A).sgw u z := by sorry

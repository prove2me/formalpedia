-- Prove2me | Theorems.hex_14.hex_ff.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_le_lam
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.le_lam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:34:43.803195+00:00
-- url     : https://prove2.me/theorems/14ffd57b-70f5-5158-88c1-e16d918a6386
-- title:
--   Fam Rec: le lam
-- statement:
--   The Fam Rec construction uses the le lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L1553-L1557
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L1553-L1557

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
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.le_lam (u : D.what₂.Word) {z : slopeLatticeData.FinPl D.what₂.LL} (hz : z ∈ (famOf L m A).ST u) :
    (famOf L m A).lenR u z / (famOf L m A).dM u ≤ (famOf L m A).lam u := by sorry

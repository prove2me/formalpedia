-- Prove2me | Theorems.hex_33.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_ta_eq
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.ta_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:14:47.947778+00:00
-- url     : https://prove2.me/theorems/3389c8a3-5e11-5cdc-a85c-d56f8d2ecc95
-- title:
--   Fam Rec: ta eq
-- statement:
--   The Fam Rec construction uses the ta eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L826-L839
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L826-L839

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.ta_eq (hτ : TauNat L) :
    2 * ∑ z ∈ SOf L, LChain2.lE z * (((tauZ L z : ℤ) : ℝ) / LChain2.ramE z) =
      ∑ w ∈ L.supp, SizeData₂.sz w (L.tau w) := by sorry

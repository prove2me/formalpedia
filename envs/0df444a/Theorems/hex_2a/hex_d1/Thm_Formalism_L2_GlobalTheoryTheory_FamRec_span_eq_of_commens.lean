-- Prove2me | Theorems.hex_2a.hex_d1.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_span_eq_of_commens
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.span_eq_of_commens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:26:00.714427+00:00
-- url     : https://prove2.me/theorems/2ad10d60-77b7-5427-b780-a869b07f4b9c
-- title:
--   Fam Rec: span eq of commens
-- statement:
--   The Fam Rec construction uses the span eq of commens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L611-L619
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L611-L619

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
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K

theorem Formalism.L2.GlobalTheoryTheory.FamRec.span_eq_of_commens {M N : Submodule (𝓞 K) V} (hNM : N ≤ M) {c : 𝓞 K} (hc : c ≠ 0)
    (hcM : ∀ y ∈ M, c • y ∈ N) : Submodule.span K (N : Set V) = Submodule.span K (M : Set V) := by sorry

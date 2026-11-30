-- Prove2me | Theorems.hex_0e.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_mem_of_loc
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.mem_of_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:15.717003+00:00
-- url     : https://prove2.me/theorems/0eb0acfd-bc1b-53bc-aaa8-14a99fc7617f
-- title:
--   Fam Rec: mem of loc
-- statement:
--   The Fam Rec construction uses the mem of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L568-L578
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L568-L578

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
omit [Module K V] [IsScalarTower (𝓞 K) K V]

theorem Formalism.L2.GlobalTheoryTheory.FamRec.mem_of_loc (M : Submodule (𝓞 K) V) (x : V)
    (h : ∀ w : slopeLatticeData.FinPl K, ∃ s : 𝓞 K, s ∉ w.1 ∧ s • x ∈ M) : x ∈ M := by sorry

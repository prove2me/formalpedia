-- Prove2me | Theorems.hex_0f.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_mem_idealSmul_of_loc
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.mem_idealSmul_of_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:17.092224+00:00
-- url     : https://prove2.me/theorems/0f226c67-ea82-5958-a45a-f023dfc02f28
-- title:
--   Fam Rec: mem ideal Smul of loc
-- statement:
--   The Fam Rec construction uses the mem ideal Smul of loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L679-L708
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L679-L708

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.mem_idealSmul_of_loc (τ : slopeLatticeData.FinPl K →₀ ℤ) (hτ : ∀ w, 0 ≤ τ w) (M : Submodule (𝓞 K) V) (x : V)
    (h : ∀ w : slopeLatticeData.FinPl K, ∃ s : 𝓞 K, s ∉ w.1 ∧ s • x ∈ (w.1 ^ (τ w).toNat) • M) :
    x ∈ HermitianLatticesTheory.idealSmul ((slopeLatticeData.idealPow τ : FI) : Submodule (𝓞 K) K) M := by sorry

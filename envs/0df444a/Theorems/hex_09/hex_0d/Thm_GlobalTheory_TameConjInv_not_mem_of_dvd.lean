-- Prove2me | Theorems.hex_09.hex_0d.Thm_GlobalTheory_TameConjInv_not_mem_of_dvd
-- name    : GlobalTheory.TameConjInv.not_mem_of_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:14:54.764755+00:00
-- url     : https://prove2.me/theorems/090db2b6-6975-5eb1-a348-f75f4567ad29
-- title:
--   Tame Conj Inv: not mem of dvd
-- statement:
--   The Tame Conj Inv construction uses the not mem of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaTorsionQuotientConjInvariantDecomposition.lean#L156-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertiaTorsionQuotientConjInvariantDecomposition.lean#L156-L168

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
import Definitions.hex_1d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTorsionQuotientConjInvariantDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open Pointwise
open GlobalTheory GlobalTheory.TameConjInv
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.TameConjInv.not_mem_of_dvd (l : ℕ) [Fact l.Prime] {n : ℕ} {w : Pl} (hn : 1 ≤ n) (hdiv : l ^ n ∣ normV w - 1) :
    ((l : ℕ) : 𝓞 ℚ) ∉ w.asIdeal := by sorry

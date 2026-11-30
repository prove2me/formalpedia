-- Prove2me | Theorems.hex_43.hex_01.Thm_GlobalTheory_not_summable_one_div_primes_eq_neg_one
-- name    : GlobalTheory.not_summable_one_div_primes_eq_neg_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:52:27.629343+00:00
-- url     : https://prove2.me/theorems/4301601b-12fc-56be-9ad7-552e44c4ee73
-- title:
--   Global Theory: not summable one div primes eq neg one
-- statement:
--   The Global Theory construction uses the not summable one div primes eq neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NotSummableInvPrimesCongrNegOne.lean#L27-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NotSummableInvPrimesCongrNegOne.lean#L27-L65

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_51.hex_0c.Def_Formalism_DirichletDensity_DirichletDensityProofs_APLogDensity
import Definitions.hex_ee.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NotSummableInvPrimesCongrNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory

theorem GlobalTheory.not_summable_one_div_primes_eq_neg_one :
    ∀ M : ℕ, 0 < M → ¬ Summable fun p : ℕ =>
      if p.Prime ∧ (p : ZMod M) = -1 then (1 : ℝ) / p else 0 := by sorry

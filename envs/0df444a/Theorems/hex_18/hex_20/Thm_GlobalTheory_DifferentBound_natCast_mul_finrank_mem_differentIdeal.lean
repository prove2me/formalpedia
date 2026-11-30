-- Prove2me | Theorems.hex_18.hex_20.Thm_GlobalTheory_DifferentBound_natCast_mul_finrank_mem_differentIdeal
-- name    : GlobalTheory.DifferentBound.natCast_mul_finrank_mem_differentIdeal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:29:09.266391+00:00
-- url     : https://prove2.me/theorems/18201185-818b-54fc-8383-eebb0642cb9f
-- title:
--   Different Bound: nat Cast mul finrank mem different Ideal
-- statement:
--   The Different Bound construction uses the nat Cast mul finrank mem different Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NatCastMulFinrankMemDifferentIdeal.lean#L98-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NatCastMulFinrankMemDifferentIdeal.lean#L98-L121

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize Pointwise
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.DifferentBound
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
omit K L

theorem GlobalTheory.DifferentBound.natCast_mul_finrank_mem_differentIdeal :
    ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (n : ℕ), 0 < n →
      (∀ 𝔭 : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∉ 𝔭.asIdeal → GlobalTheory.NT.UnramIn L 𝔭) →
      ((n * Module.finrank K L : ℕ) : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by sorry

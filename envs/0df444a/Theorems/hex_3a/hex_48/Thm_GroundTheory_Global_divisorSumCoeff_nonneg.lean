-- Prove2me | Theorems.hex_3a.hex_48.Thm_GroundTheory_Global_divisorSumCoeff_nonneg
-- name    : GroundTheory.Global.divisorSumCoeff_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:56:11.499131+00:00
-- url     : https://prove2.me/theorems/3a48a019-0e51-4664-842b-6ef87c23885e
-- title:
--   Global: divisor Sum Coeff nonneg
-- statement:
--   The Global construction uses the divisor Sum Coeff nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingDivisorSum.lean#L251-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingDivisorSum.lean#L251-L254

import Mathlib
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_55.hex_a8.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingDivisorSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal Complex Filter Topology
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open scoped ComplexOrder

theorem GroundTheory.Global.divisorSumCoeff_nonneg {ψ : Ideal (𝓞 K) → ℝ} (hψ : ∀ A B, ψ (A * B) = ψ A * ψ B)
    (hψ1 : ψ ⊤ = 1) (hψb : ∀ A, |ψ A| ≤ 1) (n : ℕ) : 0 ≤ divisorSumCoeff ψ n := by sorry

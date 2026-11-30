-- Prove2me | Theorems.hex_0b.hex_2b.Thm_GlobalTheory_HasLogGrowth_exists_extension_of_prod_mul
-- name    : GlobalTheory.HasLogGrowth.exists_extension_of_prod_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:38:14.0078+00:00
-- url     : https://prove2.me/theorems/0b2bb012-ce0f-48bd-b234-c4ee8fd35d4c
-- title:
--   Has Log Growth: exists extension of prod mul
-- statement:
--   The Has Log Growth construction uses the exists extension of prod mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ContinuousNormMulOneAddAbsLogPow.lean#L256-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ContinuousNormMulOneAddAbsLogPow.lean#L256-L282

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ContinuousNormMulOneAddAbsLogPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function Asymptotics
open scoped Topology
variable {ι : Type*} [Fintype ι] {S : Finset ι} {U : Set (ι → ℂ)}

theorem GlobalTheory.HasLogGrowth.exists_extension_of_prod_mul (hU : IsOpen U) {f : (ι → ℂ) → ℂ}
    (hf : HasLogGrowth S id U f) (l : List ι) (hl : ∀ j ∈ l, j ∈ S) :
    ∀ h : (ι → ℂ) → ℂ, DifferentiableOn ℂ h U →
      (∀ z ∈ U, z ∉ coordDivisor S id → h z = (l.map z).prod * f z) →
      ∃ f' : (ι → ℂ) → ℂ, DifferentiableOn ℂ f' U ∧ Set.EqOn f' f (U \ coordDivisor S id) := by sorry

-- Prove2me | Theorems.hex_1d.hex_b8.Thm_GlobalTheory_BorelParam_borel_param
-- name    : GlobalTheory.BorelParam.borel_param
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:54:10.228483+00:00
-- url     : https://prove2.me/theorems/1db80d43-fc3d-5a64-b251-338294fd77e5
-- title:
--   Borel Param: borel param
-- statement:
--   The Borel Param construction uses the borel param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormIteratedFDerivScaleSnd.lean#L85-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormIteratedFDerivScaleSnd.lean#L85-L204

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_d2.hex_25.Def_ReciprocityTheory_L2DbarEstimates_Localization_ChartA
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormIteratedFDerivScaleSnd
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Function
open scoped ContDiff
open GlobalTheory GlobalTheory.BorelParam

theorem GlobalTheory.BorelParam.borel_param : ∀ (d : ℕ) (U C : Set (ReciprocityTheory.L2DbarEstimates.V d)), IsOpen U → IsCompact C → C ⊆ U →
    ∀ p : ℕ → ReciprocityTheory.L2DbarEstimates.V d × ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d,
    (∀ n, ContDiffOn ℝ ∞ (p n) (U ×ˢ Set.univ)) →
    (∀ n, ∀ z ∈ U, ∀ (t : ℝ) ξ, p n (z, t • ξ) = t ^ n • p n (z, ξ)) →
    ∃ f : ReciprocityTheory.L2DbarEstimates.V d × ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d, ContDiff ℝ ∞ f ∧
      ∀ z ∈ C, ∀ ξ n, iteratedDeriv n (fun t : ℝ => f (z, t • ξ)) 0 = p n (z, ξ) := by sorry

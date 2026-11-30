-- Prove2me | Theorems.hex_06.hex_54.Thm_GroundTheory_Automorphic_Sobolev_exists_symb0_bounds
-- name    : GroundTheory.Automorphic.Sobolev.exists_symb0_bounds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:19:30.815939+00:00
-- url     : https://prove2.me/theorems/0654d9a0-85bf-5b80-afea-8479eea2e32d
-- title:
--   Sobolev: exists symb0 bounds
-- statement:
--   The Sobolev construction uses the exists symb0 bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L22-L30

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GroundTheory.Automorphic.Sobolev.exists_symb0_bounds {ι : Type*} [Fintype ι] {m : ℕ} (hm : 1 ≤ m) (c : ι → ℂ)
    (w : ι → Fin m → E) (hell : ∀ ξ : E, ξ ≠ 0 → prinSymb c w ξ ≠ 0) :
    ∃ cl Cu : ℝ, 0 < cl ∧ 0 ≤ Cu ∧ (∀ ξ, cl * ‖ξ‖ ^ m ≤ ‖symb0 c w ξ‖) ∧
      ∀ ξ, ‖symb0 c w ξ‖ ≤ Cu * ‖ξ‖ ^ m := by sorry

-- Prove2me | Theorems.hex_32.hex_d4.Thm_GlobalTheory_profile_deriv_bounds_of_le_half
-- name    : GlobalTheory.profile_deriv_bounds_of_le_half
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:35:31.997301+00:00
-- url     : https://prove2.me/theorems/32d4d08a-4050-4a5d-b631-a055fc4495d4
-- title:
--   Global Theory: profile deriv bounds of le half
-- statement:
--   The Global Theory construction uses the profile deriv bounds of le half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightProfileDerivBounds.lean#L9-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightProfileDerivBounds.lean#L9-L105

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
open GlobalTheory

theorem GlobalTheory.profile_deriv_bounds_of_le_half :
    ∀ (κ M L t c c1 c2 σ ρ : ℝ), 0 < κ → 0 ≤ M → 1 / 2 ≤ L → 0 ≤ t → t ≤ 1 → 0 ≤ c → c ≤ 1 → |c1| ≤ M → |c2| ≤ M → c1 ^ 2 ≤ M * c → 0 < σ → σ ≤ 1 / 2 → σ ≤ ρ → |t * (c1 / L * σ + c * (-κ * σ * (1 - σ)))| + |t * (c2 / L ^ 2 * σ + 2 * (c1 / L) * (-κ * σ * (1 - σ)) + c * (κ ^ 2 * σ * (1 - σ) * (1 - 2 * σ)))| ≤ 100 * (M + 1) * (κ + 1) ^ 2 * (1 - t * (c * σ)) ∧ |t * (c1 / L * σ + c * (-κ * σ * (1 - σ)))| + |t * (c2 / L ^ 2 * σ + 2 * (c1 / L) * (-κ * σ * (1 - σ)) + c * (κ ^ 2 * σ * (1 - σ) * (1 - 2 * σ)))| ≤ 100 * (M + 1) * (κ + 1) ^ 2 * (t * (c * σ) + ρ * (1 - t * (c * σ))) ∧ (t * (c1 / L * σ + c * (-κ * σ * (1 - σ)))) ^ 2 ≤ 100 * (M + 1) * (κ + 1) ^ 2 * (t * (c * σ)) * (t * (c * σ) + ρ * (1 - t * (c * σ))) := by sorry

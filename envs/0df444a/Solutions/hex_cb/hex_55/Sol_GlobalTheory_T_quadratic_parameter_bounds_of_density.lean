-- Prove2me | solution 1 for GlobalTheory.T.quadratic_parameter_bounds_of_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:08:10.102248+00:00
-- url     : https://prove2.me/submissions/84ddf166-5c90-40a9-b4de-9e51575fec3e

import Mathlib
import Definitions.hex_da.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticParameterBoundsOfDensity
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticParameterBoundsOfDensityStatement
import Theorems.hex_4d.hex_ea.Thm_GlobalTheory_weight_bound_algebra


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K₁ A N f f1 f2 ρ a l : ℝ), 0 ≤ K₁ → 0 ≤ A → 0 ≤ N → 0 ≤ f → f < 1 → 0 ≤ ρ → 0 ≤ a → a ^ 2 ≤ A * N ^ 2 → |l| ≤ A * N ^ 2 → |f1| + |f2| ≤ K₁ * (1 - f) → |f1| + |f2| ≤ K₁ * (f + ρ * (1 - f)) → f1 ^ 2 ≤ K₁ * f * (f + ρ * (1 - f)) → |f1| * a ≤ K₁ * (A + √A + 1) * (1 - f) * N ∧ (|f1| * a) ^ 2 ≤ K₁ * (A + √A + 1) * N ^ 2 * f * (f + ρ * (1 - f)) ∧ |f1 * l + f2 * a ^ 2| ≤ K₁ * (A + √A + 1) * N ^ 2 * (f + ρ * (1 - f)) ∧ |f1 * l + f2 * a ^ 2| ≤ K₁ * (A + √A + 1) * N ^ 2 * (1 - f) := by
  first | exact @GlobalTheory.weight_bound_algebra | exact GlobalTheory.weight_bound_algebra | (intros; apply GlobalTheory.weight_bound_algebra <;> assumption)
end _root_.GlobalTheory.T

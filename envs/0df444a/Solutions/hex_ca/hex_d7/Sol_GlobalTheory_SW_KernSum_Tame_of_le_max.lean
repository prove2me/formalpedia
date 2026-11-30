-- Prove2me | solution 1 for GlobalTheory.SW.KernSum.Tame.of_le_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:43:10.837399+00:00
-- url     : https://prove2.me/submissions/2fc13738-76f9-4474-b71a-c4ca51bab248

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Real Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSum
variable {ι : Type} {a : ι → ℝ}
namespace GlobalTheory.SW.KernSum
namespace Tame
theorem _root_.solution (ha : ∀ i, 0 ≤ a i) {x y z : ι → ℝ} (hx : Tame a x) (hy : Tame a y)
    {k : ℝ} (hk : 0 ≤ k) (h : ∀ i, z i ≤ k * x i ∨ z i ≤ k * y i) : Tame a z := by
  intro c hc
  refine ((hx (c * k) (mul_nonneg hc hk)).add (hy (c * k) (mul_nonneg hc hk))).of_nonneg_of_le
    (fun i => mul_nonneg (ha i) (Real.exp_pos _).le) fun i => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (ha i)
  rcases h i with h | h
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hc
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hc
end Tame
end GlobalTheory.SW.KernSum

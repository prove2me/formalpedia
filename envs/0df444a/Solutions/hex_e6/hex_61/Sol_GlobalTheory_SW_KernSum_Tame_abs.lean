-- Prove2me | solution 1 for GlobalTheory.SW.KernSum.Tame.abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:01:28.383654+00:00
-- url     : https://prove2.me/submissions/dddb8f97-3290-4e2d-a266-ce41dd6c0d6a

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul
import Theorems.hex_ca.hex_d7.Thm_GlobalTheory_SW_KernSum_Tame_of_le_max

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
theorem _root_.solution (ha : ∀ i, 0 ≤ a i) {x : ι → ℝ} (hx : Tame a x) (hy : Tame a fun i => -x i) :
    Tame a fun i => |x i| :=
  hx.of_le_max ha hy zero_le_one fun i => by
    rcases abs_cases (x i) with h | h
    · left; linarith [h.1]
    · right; linarith [h.1]
end Tame
end GlobalTheory.SW.KernSum

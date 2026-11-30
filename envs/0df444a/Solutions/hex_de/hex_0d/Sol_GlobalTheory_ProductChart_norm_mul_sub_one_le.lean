-- Prove2me | solution 1 for GlobalTheory.ProductChart.norm_mul_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:27:31.372023+00:00
-- url     : https://prove2.me/submissions/61352b83-a277-408a-8aad-50511e230423

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
omit [NormedAlgebra ℝ A] [CompleteSpace A]
namespace GlobalTheory.ProductChart
theorem _root_.solution {x y : A} {a b : ℝ} (hx : ‖x - 1‖ ≤ a - 1) (hy : ‖y - 1‖ ≤ b - 1) :
    ‖x * y - 1‖ ≤ a * b - 1 := by
  have h : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by noncomm_ring
  have h1 := norm_mul_le (x - 1) (y - 1)
  have h2 : ‖x - 1‖ * ‖y - 1‖ ≤ (a - 1) * (b - 1) :=
    mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have h3 := norm_add₃_le (a := (x - 1) * (y - 1)) (b := x - 1) (c := y - 1)
  rw [h]; nlinarith
end GlobalTheory.ProductChart

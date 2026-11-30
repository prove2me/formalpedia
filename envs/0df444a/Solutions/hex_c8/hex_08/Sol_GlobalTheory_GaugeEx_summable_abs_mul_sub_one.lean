-- Prove2me | solution 1 for GlobalTheory.GaugeEx.summable_abs_mul_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:24:23.717596+00:00
-- url     : https://prove2.me/submissions/1150f9f2-7663-4b5a-82d4-ff054c1db15a

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_fb.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TailProdMulOfLatticeMassMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx
namespace GlobalTheory.GaugeEx
theorem _root_.solution {ι : Type} {a a' : ι → ℝ} (ha : Summable fun v => |a v - 1|)
    (ha' : Summable fun v => |a' v - 1|) : Summable fun v => |a v * a' v - 1| := by
  have h1 : Summable fun v => |a v - 1| * |a' v - 1| := by
    refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_)
      (ha.mul_right (∑' w, |a' w - 1|))
    exact mul_le_mul_of_nonneg_left (ha'.le_tsum v fun w _ => abs_nonneg _) (abs_nonneg _)
  refine Summable.of_nonneg_of_le (fun v => abs_nonneg _) (fun v => ?_) ((h1.add ha).add ha')
  have : a v * a' v - 1 = (a v - 1) * (a' v - 1) + (a v - 1) + (a' v - 1) := by ring
  rw [this, ← abs_mul]
  exact abs_add_three _ _ _
end GlobalTheory.GaugeEx

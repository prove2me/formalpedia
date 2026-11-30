-- Prove2me | solution 1 for SumProduct.place_construction_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T02:05:20.171947+00:00
-- url     : https://prove2.me/submissions/57cc712c-d604-47d0-a7cf-d36abd080498

import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_e1.hex_b5.Def_SumProduct_GoldenRatio
import Definitions.hex_65.hex_0c.Def_SumProduct_UnitSeparation
import Definitions.hex_2f.hex_af.Def_SumProduct_Martinet
import Definitions.hex_0b.hex_ee.Def_SumProduct_AdditiveCount
import Definitions.hex_99.hex_51.Def_SumProduct_MultiplicativeCount
import Definitions.hex_e6.hex_ca.Def_SumProduct_RegulatorBound
import Definitions.hex_f7.hex_c7.Def_SumProduct_Construction
import Theorems.hex_27.hex_3d.Thm_SumProduct_place_translate_bound
import Theorems.hex_d4.hex_29.Thm_SumProduct_mem_boxMult
attribute [local simp] SumProduct.mem_boxMult



set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct
namespace SumProduct
theorem _root_.solution {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (w : NumberField.InfinitePlace K) {Y : ℝ} {g : (𝓞 K)ˣ} (hg : g ∈ boxMult K Y)
    {n : ℕ} {r : ℝ} {b : 𝓞 K} (hb : b ∈ boxAdd K r) :
    w (((g : 𝓞 K) * ((n : 𝓞 K) + b) : 𝓞 K) : K) ≤ Real.exp Y * ((n : ℝ) + r) := by
  have hgpos : 0 < w ((g : 𝓞 K) : K) :=
    NumberField.InfinitePlace.pos_iff.mpr (NumberField.Units.coe_ne_zero g)
  have hgle : w ((g : 𝓞 K) : K) ≤ Real.exp Y := by
    have hlog : Real.log (w ((g : 𝓞 K) : K)) ≤ Y :=
      le_trans (le_abs_self _) ((mem_boxMult.mp hg) w)
    calc w ((g : 𝓞 K) : K) = Real.exp (Real.log (w ((g : 𝓞 K) : K))) := (Real.exp_log hgpos).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.mpr hlog
  have hble : w (((n : 𝓞 K) + b : 𝓞 K) : K) ≤ (n : ℝ) + r := (place_translate_bound w n hb).2
  have hcoe : (((g : 𝓞 K) * ((n : 𝓞 K) + b) : 𝓞 K) : K)
      = ((g : 𝓞 K) : K) * (((n : 𝓞 K) + b : 𝓞 K) : K) := by push_cast; ring
  rw [hcoe, map_mul]
  exact mul_le_mul hgle hble (apply_nonneg w _) (Real.exp_pos Y).le
end SumProduct

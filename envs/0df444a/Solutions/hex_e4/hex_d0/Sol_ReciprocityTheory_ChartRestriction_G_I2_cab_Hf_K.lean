-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_Hf_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:28:58.189142+00:00
-- url     : https://prove2.me/submissions/c2d5f2a6-3f90-45a3-8887-9207e88bae18

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
import Theorems.hex_6d.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_smul_r
import Theorems.hex_04.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_sum_r
import Theorems.hex_6a.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_e_mem
import Theorems.hex_dc.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_proj_one_of_mem
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {X : PT E}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (K : Submodule ℝ (Vsp X.dim)) (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0)
    (v u : Vsp X.dim) (hu : u ∈ K) : Hf v u = ∑ j, Col.z K j u * Col.z K j v := by
  conv_lhs => rw [← Col.proj_one_of_mem hK hu]
  simp only [Col.p1, Col.Hf_sum_r, Col.Hf_smul_r]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr : (starRingEnd ℂ) (Col.z K j u) = Col.z K j u := by
    apply Complex.conj_eq_iff_im.mpr
    exact hK u hu _ (Col.e_mem K j)
  rw [hr]; rfl
end ReciprocityTheory.ChartRestriction.G.I2

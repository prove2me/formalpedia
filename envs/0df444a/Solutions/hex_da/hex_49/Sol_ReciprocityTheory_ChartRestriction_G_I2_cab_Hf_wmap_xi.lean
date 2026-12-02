-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_Hf_wmap_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:36:38.913572+00:00
-- url     : https://prove2.me/submissions/73e380f0-5993-485d-bfa8-e48aab6fe441

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
import Theorems.hex_09.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_z_xi
import Theorems.hex_ab.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_smul_l
import Theorems.hex_49.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_sub_l
import Theorems.hex_c2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_sum_l
import Theorems.hex_ba.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_swap
import Theorems.hex_fb.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_wmap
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
variable {E : Type} [Field E] [NumberField E] {X : PT E}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {I : Submodule ℤ (Vsp X.dim)} (hK : ∀ a ∈ IR I, ∀ b ∈ IR I, (Hf a b).im = 0)
    {ξ : Vsp X.dim} (hξ : ∀ a ∈ I, Hf ξ a = 0) (x : Vsp X.dim) : Hf (Col.wmap (IR I) x) (Col.wmap (IR I) ξ) = Hf x ξ := by
  have hp1 : Col.p1 (IR I) ξ = 0 := by
    simp [Col.p1, cab_z_xi hξ]
  have hp2 : Col.p2 (IR I) ξ = ξ := by rw [Col.p2, hp1, sub_zero]
  rw [Col.Hf_wmap hK, hp2, Col.p2, Col.Hf_sub_l]
  have : Hf (Col.p1 (IR I) x) ξ = 0 := by
    simp only [Col.p1, Col.Hf_sum_l, Col.Hf_smul_l]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Col.Hf_swap, ← Col.z, cab_z_xi hξ, map_zero, mul_zero]
  rw [this, sub_zero]
end ReciprocityTheory.ChartRestriction.G.I2

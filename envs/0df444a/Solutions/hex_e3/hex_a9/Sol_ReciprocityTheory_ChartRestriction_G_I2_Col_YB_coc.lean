-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.YB_coc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:41:01.802237+00:00
-- url     : https://prove2.me/submissions/d8e85e6e-cc99-48c5-abc7-6b2369fe1ae9

import Definitions.hex_d9.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_MemOfProjTwoEqZero
import Definitions.hex_3e.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropASt
import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
import Theorems.hex_03.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_exp_sign
import Theorems.hex_12.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_YB_lat
import Theorems.hex_80.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_YB_ka
import Theorems.hex_fb.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_wmap
import Theorems.hex_95.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_hK_of
import Theorems.hex_de.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_herm_im_proj_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
include hI
variable (hP : Ext.PackingCount)
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (q : ℕ) : (YB hI hP q).Coc q := by
  intro γ hγ γ' hγ'
  rw [YB_lat] at hγ hγ'
  obtain ⟨x, hx, rfl⟩ := mem_GB.1 hγ
  obtain ⟨y, hy, rfl⟩ := mem_GB.1 hγ'
  have hxy : x + y ∈ Ip X I := (Ip X I).add_mem hx hy
  obtain ⟨k, hk⟩ := X.integral x y hx.1 hy.1
  rw [← map_add, YB_ka hI hP q hxy, YB_ka hI hP q hx, YB_ka hI hP q hy, Hf_wmap (hK_of hI),
    herm_im_proj_two hI hx hy, hk, exp_sign]
  have he := X.eps_add x hx.1 y hy.1
  rw [hk, show Real.pi * (k : ℝ) = (k : ℝ) * Real.pi by ring, Real.cos_int_mul_pi] at he
  have hc : (X.eps (x + y) : ℂ) = (X.eps x : ℂ) * X.eps y * (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) he
    push_cast at this ⊢
    exact this
  rw [hc, mul_pow, mul_pow]
end ReciprocityTheory.ChartRestriction.G.I2.Col

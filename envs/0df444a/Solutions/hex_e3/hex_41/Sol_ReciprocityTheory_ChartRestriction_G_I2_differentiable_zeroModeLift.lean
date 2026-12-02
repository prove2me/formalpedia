-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.differentiable_zeroModeLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:13.902155+00:00
-- url     : https://prove2.me/submissions/fb1131f5-6967-41c7-a11f-0e8d7638ef0f

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
import Theorems.hex_62.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_z_diff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (I : Submodule ℤ (Vsp X.dim)) (q : ℕ) (β : EuclideanSpace ℂ (Fin (Col.gB (IR I))) → ℂ)
    (hβ : Differentiable ℂ β) : Differentiable ℂ (Col.F0 I q β) := by
  have hS : Differentiable ℂ (fun v => Col.S (IR I) v) := by
    have : (fun v => Col.S (IR I) v) = fun v => ∑ k, (Col.z (IR I) k v) ^ 2 := rfl
    rw [this]
    exact Differentiable.fun_sum fun k _ => (cab_z_diff _ k).pow 2
  have : Col.F0 I q β = fun v => cexp ((q * Real.pi / 2 : ℂ) * Col.S (IR I) v) * β (Col.wmap (IR I) v) := rfl
  rw [this]
  exact ((hS.const_mul _).cexp).mul (hβ.comp (Col.wmap (IR I)).differentiable)
end ReciprocityTheory.ChartRestriction.G.I2

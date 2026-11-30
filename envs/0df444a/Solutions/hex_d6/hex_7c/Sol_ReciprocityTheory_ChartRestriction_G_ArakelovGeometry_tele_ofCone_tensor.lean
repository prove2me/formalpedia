-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.tele_ofCone_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:18:12.322208+00:00
-- url     : https://prove2.me/submissions/0fc9e8f3-e93a-48c2-8ac8-af96a4fd67cd

import Definitions.hex_55.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsBergDensity
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Theorems.hex_83.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_herm_ext
import Theorems.hex_ad.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_rho_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Asymptotics
open scoped ComplexOrder
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution (m₀ m₁ : ConeMetric ℂ (Ix κ)) :
    HermLine.ofCone m₁ = (HermLine.ofCone m₀).tensor (ratioLine m₀ m₁) := by
  apply tele_herm_ext
  · show (1 : Unit → ℤ) = 1 + 0
    simp
  · funext z
    show m₁.ρ z = m₀.ρ z * (m₁.ρ z / m₀.ρ z)
    by_cases hz : z = 0
    · subst hz
      rw [tele_rho_zero, tele_rho_zero]
      simp
    · rw [mul_div_cancel₀ _ (m₀.pos z hz).ne']
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry

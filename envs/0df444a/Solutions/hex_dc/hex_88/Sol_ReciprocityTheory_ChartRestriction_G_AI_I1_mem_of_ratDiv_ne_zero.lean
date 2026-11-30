-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.mem_of_ratDiv_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:50:26.291133+00:00
-- url     : https://prove2.me/submissions/afb28932-37dc-4d14-8422-2752657c609a

import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_c0.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_IsHomogeneousOfIsMultiHomogIdeal
import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Theorems.hex_7a.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_mem_divSupp_of_divCycle_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {V W : Ideal (MRingOver F ι)} {f g : MRingOver F ι}
    (h : ratDiv V f g W ≠ 0) : W ∈ divSupp V f ∨ W ∈ divSupp V g := by
  by_contra hc
  rw [not_or] at hc
  apply h
  have hf : divCycle V f W = 0 := by
    by_contra h'
    exact hc.1 (mem_divSupp_of_divCycle_ne_zero h')
  have hg : divCycle V g W = 0 := by
    by_contra h'
    exact hc.2 (mem_divSupp_of_divCycle_ne_zero h')
  simp [ratDiv, hf, hg]
end ReciprocityTheory.ChartRestriction.G.AI.I1

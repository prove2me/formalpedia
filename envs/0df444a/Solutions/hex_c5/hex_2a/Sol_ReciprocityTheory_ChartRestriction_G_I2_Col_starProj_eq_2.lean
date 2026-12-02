-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.Col.starProj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:09:05.399264+00:00
-- url     : https://prove2.me/submissions/b196d973-a03e-40de-ada4-b0c600eb2bc2

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Theorems.hex_e5.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_p2_mem_Z2_of_mem_Z2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {ι : Type} [Fintype ι]
variable (K : Submodule ℝ (EuclideanSpace ℂ ι))
variable {K}
variable (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0)
include hK
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (v : EuclideanSpace ℂ ι) : (V2 K).starProjection v = p2 K v := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (p2_mem_Z2_of_mem_Z2 hK v) fun w hw => ?_
  have h1 : v - p2 K v = p1 K v := by
    rw [p2]
    abel
  have h2 : p1 K v ∈ span1 K :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  rw [h1]
  exact Submodule.inner_right_of_mem_orthogonal h2 hw
end ReciprocityTheory.ChartRestriction.G.I2.Col

-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.Col.norm_wmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:23:55.903179+00:00
-- url     : https://prove2.me/submissions/9cf781e3-4f1c-4123-84dc-d4178346a041

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Theorems.hex_c1.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_jj
import Theorems.hex_0f.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_I2_Col_jj_wmap__b94ff5905b0f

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
theorem _root_.solution (v : EuclideanSpace ℂ ι) : ‖wmap K v‖ = ‖p2 K v‖ := by
  rw [← norm_jj K (wmap K v), jj_wmap' hK]
end ReciprocityTheory.ChartRestriction.G.I2.Col

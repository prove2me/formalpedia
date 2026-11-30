-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.mem_Mb_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:48:14.887325+00:00
-- url     : https://prove2.me/submissions/8de01561-ce2c-4a21-afe6-4625b7bae243

import Definitions.hex_0f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RegTie
import Definitions.hex_90.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_RegTieAsm
import Theorems.hex_61.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_mem_Mb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (l : Level H) :
    ((l.M ^ 2 : ℕ) : 𝓞 E) ∈ l.Mb ^ 2 := by
  rw [Nat.cast_pow]
  exact Ideal.pow_mem_pow (mem_Mb l) 2
end ReciprocityTheory.ChartRestriction.G.PullbackSections

-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI.bb_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:12:28.860743+00:00
-- url     : https://prove2.me/submissions/2be4f02b-9279-4fca-80c5-0818e2d8b210

import Definitions.hex_32.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ModelLat
import Definitions.hex_d0.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ExistsSmallMemIdeal
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Theorems.hex_c8.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MLI_halfDiffNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open scoped Pointwise
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI
theorem _root_.solution (D : D7) : D.host.𝔟 ≠ ⊥ := by
  intro h
  have h0 := (halfDiffNorm D).1
  rw [h, Ideal.absNorm_bot] at h0
  exact lt_irrefl 0 h0
end ReciprocityTheory.ChartRestriction.G.PullbackSections.MLI

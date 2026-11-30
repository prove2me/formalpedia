-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.chartValueRamified_of_anyLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:51:36.081044+00:00
-- url     : https://prove2.me/submissions/6d8b1c22-8cba-475c-a351-85a5d431503e

import Definitions.hex_e3.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlace
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hG : ChartValueRamifiedAnyLevel) : ChartValueBoundRamified := by
  intro D T h j hj inst hs Tc io
  exact hG D T h j hj hs _ _ _ Tc io io (fun a b hab => congrArg io (Subtype.ext hab))
end ReciprocityTheory.ChartRestriction.G.PullbackSections

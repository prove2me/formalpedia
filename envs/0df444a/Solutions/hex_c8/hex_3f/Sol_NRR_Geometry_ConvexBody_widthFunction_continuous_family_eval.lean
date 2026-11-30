-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.widthFunction_continuous_family_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:11:11.185134+00:00
-- url     : https://prove2.me/submissions/b5618f89-2904-45ec-90fc-95dcea52298a

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    {K : α → ConvexBody E} (hK : WidthContinuousFamily K) :
    Continuous fun p : α × E => widthFunction (K p.1) p.2 :=
  hK
end NRR.Geometry.ConvexBody

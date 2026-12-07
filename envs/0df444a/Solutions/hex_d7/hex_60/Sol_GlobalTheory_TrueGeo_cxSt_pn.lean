-- Prove2me | solution 1 for GlobalTheory.TrueGeo.cxSt_pn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:44:41.578276+00:00
-- url     : https://prove2.me/submissions/c7476579-e835-4ea1-a7df-e1e29b3a20b3

import Mathlib
import Definitions.hex_68.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CxStage
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.CxPts Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo
theorem _root_.solution : (cxSt F).pn = Var.pn := rfl
end GlobalTheory.TrueGeo

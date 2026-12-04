-- Prove2me | solution 1 for GlobalTheory.GalTw.Rule.fromT_tw_test
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:11:56.381755+00:00
-- url     : https://prove2.me/submissions/11b60cb1-56a3-4ffc-8e9a-1e5b7821f0d6

import Mathlib
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
import Definitions.hex_cd.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjugateSectionValuesSemilinear
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans
import Theorems.hex_fb.hex_84.Thm_GlobalTheory_reduced_finiteType_iff_testRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.GalTw
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CoefChangeCompare (Natural FromT ValueWD map_trans evR_spec evR_not evR_map)
open GlobalTheory.GalTw.Rule
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {ta : c.F ≃+* c.F}
namespace GlobalTheory.GalTw.Rule
theorem _root_.solution (h : Fixes c ta) (hA : AllTest Xo c) (p : TRing c.F) (y : FrPt Xo c p.R) :
    FromT (twPt h y) := by
  haveI : IsReduced (Tw ta p.R) := ((GlobalTheory.reduced_finiteType_iff_testRing c.F).2 p).2
  exact hA _ _
end GlobalTheory.GalTw.Rule

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Link.given_of_use
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T03:30:02.843038+00:00
-- url     : https://prove2.me/submissions/78af495f-fba6-42c8-93fe-7d2ca4329b55

import Mathlib
import Definitions.hex_5f.hex_68.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_InputsOfUse
import Definitions.hex_ab.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_ProvHSOfUse
import Definitions.hex_4d.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_NineFreeOfUse
import Definitions.hex_0b.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GivenOfAllInputs
import Definitions.hex_c3.hex_75.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_MoriwakiBigness_HilbertSamuelApplications_GivenOfUse
import Theorems.hex_e0.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Giv_inputs_of_use
import Theorems.hex_f7.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Link_nineFree_of_use
import Theorems.hex_33.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_Link_provHS_of_use
import Theorems.hex_02.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Top_modelClause_holds
import Theorems.hex_89.hex_41.Thm_GlobalTheory_CompanionTheory_Segre_numericalSegre_closed
import Theorems.hex_51.hex_16.Thm_GlobalTheory_KeyFam_keyFormula_holds
import Theorems.hex_e7.hex_b1.Thm_GlobalTheory_T_analytic_provision_holds
import Theorems.hex_ad.hex_3e.Thm_GlobalTheory_T_final_theorem_of_inputs_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Link
namespace GlobalTheory.CompanionTheory.Ar.Link
theorem _root_.solution :
    ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → PositivityTheory.MbHsUse.HSUse → ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiBigStatement → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → GlobalTheory.Published.SemiAbelianHomExtension → HT.FarguesHodgeTate → Flat.GagaSections → GroundTheory.Heights₂.Heights.LineOfLargeDegree.Statement → Top.Given := by
  intro hAI hU hBig hRes hSA hHT hGaga hLine
  exact GlobalTheory.T.final_theorem_of_inputs_left GlobalTheory.CompanionTheory.Ar.Top.modelClause_holds GlobalTheory.KeyFam.keyFormula_holds hSA
    GlobalTheory.CompanionTheory.Segre.numericalSegre_closed hRes hHT hGaga hLine
    (GlobalTheory.CompanionTheory.Ar.Giv.inputs_of_use hAI hU hBig hRes) (provHS_of_use hAI hU hBig hRes) GlobalTheory.T.analytic_provision_holds
    (nineFree_of_use hAI hU hBig hRes)
end GlobalTheory.CompanionTheory.Ar.Link

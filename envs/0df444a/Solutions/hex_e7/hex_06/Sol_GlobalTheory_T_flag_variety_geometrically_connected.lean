-- Prove2me | solution 1 for GlobalTheory.T.flag_variety_geometrically_connected
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:34.985662+00:00
-- url     : https://prove2.me/submissions/ef30153d-4481-4908-8ed1-7a75ce6343ab

import Mathlib
import Definitions.hex_aa.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyGeometricallyConnected
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_8c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyGeometricallyConnectedStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_59.hex_76.Thm_GlobalTheory_FlagQ_geometricallyConnected_genericFibre
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ), GeometricallyConnected (pullback.snd (GlobalTheory.FlagZ.flStr ι N) (spMap (algebraMap ℤ ℚ))) := by
  first | exact @GlobalTheory.FlagQ.geometricallyConnected_genericFibre | exact GlobalTheory.FlagQ.geometricallyConnected_genericFibre | (intros; apply GlobalTheory.FlagQ.geometricallyConnected_genericFibre <;> assumption)
end _root_.GlobalTheory.T

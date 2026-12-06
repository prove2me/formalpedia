-- Prove2me | solution 2 for GlobalTheory.T.fundamental_domain_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:52:48.31466+00:00
-- url     : https://prove2.me/submissions/034b9fde-a5e1-42d3-a191-fd5ce6c031c5

import Mathlib
import Definitions.hex_9e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainProperty
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_02.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainPropertyStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_df.hex_e2.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Dom := by
  first | exact @GlobalTheory.CompanionTheory.ColumnSplitting.dom | exact GlobalTheory.CompanionTheory.ColumnSplitting.dom | (intros; apply GlobalTheory.CompanionTheory.ColumnSplitting.dom <;> assumption)
end _root_.GlobalTheory.T

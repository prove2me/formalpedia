-- Prove2me | Theorems.hex_12.hex_33.Thm_GlobalTheory_CompanionTheory_RatGen_ru_inv_val
-- name    : GlobalTheory.CompanionTheory.RatGen.ru_inv_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:52:51.248863+00:00
-- url     : https://prove2.me/theorems/12330846-8a3a-5f59-a2f8-602a30a0d568
-- title:
--   Rat Gen: ru inv val
-- statement:
--   The Rat Gen construction uses the ru inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalGroupLeOfGeneratorsMem.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RationalGroupLeOfGeneratorsMem.lean#L47-L47

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryUnnSubgroupEqTopOfLeviUnipotentWeyl
import Definitions.hex_a2.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalGroupLeOfGeneratorsMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatGen
open GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.Gen
variable {D : D7} {n : ℕ}

theorem GlobalTheory.CompanionTheory.RatGen.ru_inv_val (u : GL (Fin n) D.host.E) : ((ru u)⁻¹).1 = rm (u⁻¹).1 := by sorry

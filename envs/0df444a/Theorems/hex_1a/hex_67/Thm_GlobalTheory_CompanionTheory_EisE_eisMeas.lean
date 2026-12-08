-- Prove2me | Theorems.hex_1a.hex_67.Thm_GlobalTheory_CompanionTheory_EisE_eisMeas
-- name    : GlobalTheory.CompanionTheory.EisE.eisMeas
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T03:09:21.607707+00:00
-- url     : https://prove2.me/theorems/1a67eae4-bef0-5201-80a6-d35d080da752
-- title:
--   Eis E: eis Meas
-- statement:
--   The Eis E construction uses the eis Meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisMeas.lean#L21-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisMeas.lean#L21-L261

import Mathlib
import Definitions.hex_0c.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdNonnegReal
import Definitions.hex_b6.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixApplyInrInr
import Definitions.hex_09.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetIntOff
import Definitions.hex_7b.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisMeas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Em
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisE
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.CompanionTheory.EisE.eisMeas : IdemEx → BumpEx → Major → FixW → FixTh → ThProd → MuCell → FibEx → RCell → TopX → AlgRich → SigLaw → OrbEx →
    EisMeas := by sorry

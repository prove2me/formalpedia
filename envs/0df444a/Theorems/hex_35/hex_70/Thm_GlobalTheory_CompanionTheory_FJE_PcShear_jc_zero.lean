-- Prove2me | Theorems.hex_35.hex_70.Thm_GlobalTheory_CompanionTheory_FJE_PcShear_jc_zero
-- name    : GlobalTheory.CompanionTheory.FJE.PcShear.jc_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T18:02:59.841844+00:00
-- url     : https://prove2.me/theorems/3570a28c-e630-5baf-9270-53684937d7ae
-- title:
--   Pc Shear: jc zero
-- statement:
--   The Pc Shear construction uses the jc zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialCoefficientHeisenbergExpansion.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialCoefficientHeisenbergExpansion.lean#L22-L29

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEisensteinLevelSubgroup
import Definitions.hex_d7.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumMeas
import Definitions.hex_bf.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentAdditiveLaw
import Definitions.hex_dc.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterPropertiesStatement
import Definitions.hex_54.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterCommutatorStatement
import Definitions.hex_f5.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalPointsHeisenbergGroupStatement
import Definitions.hex_0c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftConjHeisenbergStatement
import Definitions.hex_24.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCoefficientEquivarianceStatement
import Definitions.hex_d4.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialCoefficientHeisenbergExpansion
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FJE GlobalTheory.CompanionTheory.FJE.PcShear

theorem GlobalTheory.CompanionTheory.FJE.PcShear.jc_zero {D : D7} {ρ p : ℕ} (y : Mx D ρ p) : GlobalTheory.CompanionTheory.FJE.jc y 0 = 0 := by sorry

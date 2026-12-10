-- Prove2me | Theorems.hex_44.hex_19.Thm_GlobalTheory_CompanionTheory_WeilTheta_weilThetaConvergence_of_siegelSet
-- name    : GlobalTheory.CompanionTheory.WeilTheta.weilThetaConvergence_of_siegelSet
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T01:06:36.511429+00:00
-- url     : https://prove2.me/theorems/4419d181-e1a6-5789-a162-be1961a6392e
-- title:
--   Weil Theta: weil Theta Convergence of siegel Set
-- statement:
--   The Weil Theta construction uses the weil Theta Convergence of siegel Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaConvergenceOfSiegelSet.lean#L22-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaConvergenceOfSiegelSet.lean#L22-L64

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_71.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeilStatement
import Definitions.hex_43.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeIntegralZeroVarsLtTop
import Definitions.hex_fc.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLeFundamentalSetStatement
import Definitions.hex_83.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfiniteStatement
import Definitions.hex_63.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameRankLeWittIndexStatement
import Definitions.hex_f6.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelSetCompactReductionStatement
import Definitions.hex_48.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaConvergenceOfSiegelSet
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.SiegelFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilTheta

theorem GlobalTheory.CompanionTheory.WeilTheta.weilThetaConvergence_of_siegelSet (hRT : GlobalTheory.Published.SiegelSetUnitary) : GlobalTheory.Published.WeilThetaConvergence := by sorry

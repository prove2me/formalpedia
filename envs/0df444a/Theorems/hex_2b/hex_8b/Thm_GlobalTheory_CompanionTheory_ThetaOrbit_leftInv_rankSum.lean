-- Prove2me | Theorems.hex_2b.hex_8b.Thm_GlobalTheory_CompanionTheory_ThetaOrbit_leftInv_rankSum
-- name    : GlobalTheory.CompanionTheory.ThetaOrbit.leftInv_rankSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:07:31.939935+00:00
-- url     : https://prove2.me/theorems/2b8bedc2-68d6-57d2-9b2a-25a185a6e90e
-- title:
--   Theta Orbit: left Inv rank Sum
-- statement:
--   The Theta Orbit construction uses the left Inv rank Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOfTsumEnormLtTop.lean#L172-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOfTsumEnormLtTop.lean#L172-L191

import Mathlib
import Definitions.hex_95.hex_3f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_ThetaOrbits
import Definitions.hex_83.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeVecMulLinearEq
import Definitions.hex_51.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfinite
import Definitions.hex_37.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsoluteThetaIntegralLeContinuousSeminorm
import Definitions.hex_13.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOfTsumEnormLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaOrbit
variable {D : D7}

theorem GlobalTheory.CompanionTheory.ThetaOrbit.leftInv_rankSum (V : HSp D) {r n : ℕ} (φ : Mx D V.rank n → ℂ) (c : Matrix (Fin r) (Fin n) D.host.E) (s : ℕ) :
    LeftInv (GQ V) fun h => ∑' x : {x : Matrix (Fin V.rank) (Fin r) D.host.E // x.rank = s},
      φ (GlobalTheory.SiegelFormula.invPt V h (x.1 * c)) := by sorry

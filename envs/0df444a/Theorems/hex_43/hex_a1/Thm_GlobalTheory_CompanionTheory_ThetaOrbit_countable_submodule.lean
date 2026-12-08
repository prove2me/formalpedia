-- Prove2me | Theorems.hex_43.hex_a1.Thm_GlobalTheory_CompanionTheory_ThetaOrbit_countable_submodule
-- name    : GlobalTheory.CompanionTheory.ThetaOrbit.countable_submodule
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:06:28.281237+00:00
-- url     : https://prove2.me/theorems/43a1362b-3e5f-510e-8a67-14665d66780b
-- title:
--   Theta Orbit: countable submodule
-- statement:
--   The Theta Orbit construction uses the countable submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOfTsumEnormLtTop.lean#L146-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOfTsumEnormLtTop.lean#L146-L150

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
variable {K : Type} [Field K]

theorem GlobalTheory.CompanionTheory.ThetaOrbit.countable_submodule [Countable K] (n : ℕ) : Countable (Submodule K (Fin n → K)) := by sorry

-- Prove2me | Theorems.hex_15.hex_00.Thm_GlobalTheory_CompanionTheory_EisUnfold_colJoin_neg
-- name    : GlobalTheory.CompanionTheory.EisUnfold.colJoin_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:48:45.956718+00:00
-- url     : https://prove2.me/theorems/15001b91-fcb5-51c5-8221-fc2c4867cde3
-- title:
--   Eis Unfold: col Join neg
-- statement:
--   The Eis Unfold construction uses the col Join neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColJoinColLColR.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColJoinColLColR.lean#L70-L73

import Definitions.hex_f2.hex_cd.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_Unfold2
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisUnfold
variable {R : Type*} {m r s : ℕ}

theorem GlobalTheory.CompanionTheory.EisUnfold.colJoin_neg [Neg R] (y₁ : Matrix (Fin m) (Fin r) R) (y₂ : Matrix (Fin m) (Fin s) R) :
    colJoin (-y₁) (-y₂) = -colJoin y₁ y₂ := by sorry

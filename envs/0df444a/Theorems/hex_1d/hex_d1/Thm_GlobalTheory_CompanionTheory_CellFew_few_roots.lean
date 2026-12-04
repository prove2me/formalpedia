-- Prove2me | Theorems.hex_1d.hex_d1.Thm_GlobalTheory_CompanionTheory_CellFew_few_roots
-- name    : GlobalTheory.CompanionTheory.CellFew.few_roots
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:01:21.566575+00:00
-- url     : https://prove2.me/theorems/1dd12e05-23d8-5a0c-8377-8e3651aa7f6d
-- title:
--   Cell Few: few roots
-- statement:
--   The Cell Few construction uses the few roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixEqBlockDecomposition.lean#L36-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixEqBlockDecomposition.lean#L36-L88

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_2b.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixEqBlockDecomposition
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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellFew

theorem GlobalTheory.CompanionTheory.CellFew.few_roots {m p M : ℕ} {Ω : Fin m → Type} [∀ i, Field (Ω i)] [∀ i, CharZero (Ω i)]
    (A B : ∀ i, Matrix (Fin p) (Fin p) (Ω i)) (h1 : ∀ i, Matrix.det (A i - B i) ≠ 0)
    (t : Fin M → ℚ) (ht : Function.Injective t) :
    Set.ncard {j | ¬ ∀ i, Matrix.det (A i - ((t j : ℚ) : Ω i) • B i) ≠ 0} ≤ m * p := by sorry

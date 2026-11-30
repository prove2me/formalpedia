-- Prove2me | Theorems.hex_1f.hex_78.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_lWord_neg_eq
-- name    : GlobalTheory.CompanionTheory.RgKeyTransfer.lWord_neg_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:58:42.142779+00:00
-- url     : https://prove2.me/theorems/1f787cef-67e4-5f26-8b79-0e342b76868b
-- title:
--   Rg Key Transfer: l Word neg eq
-- statement:
--   The Rg Key Transfer construction uses the l Word neg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L93-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L93-L103

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKeyTransfer
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.Lap.LemK PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgKeyTransfer.lWord_neg_eq {F F' : Matrix (Fin n) (Fin n) ℂ → ℂ} (hFF : Set.EqOn F F' (OmegaSet n))
    (D : List (Matrix (Fin n) (Fin n) ℂ)) :
    Set.EqOn (lWord (D.map Neg.neg) F) (lwM D F') (OmegaSet n) := by sorry

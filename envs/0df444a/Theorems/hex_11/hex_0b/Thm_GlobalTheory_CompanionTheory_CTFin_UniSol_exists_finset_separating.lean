-- Prove2me | Theorems.hex_11.hex_0b.Thm_GlobalTheory_CompanionTheory_CTFin_UniSol_exists_finset_separating
-- name    : GlobalTheory.CompanionTheory.CTFin.UniSol.exists_finset_separating
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:06:39.15857+00:00
-- url     : https://prove2.me/theorems/110b3acb-e501-571e-80fe-01efc087cc1f
-- title:
--   Uni Sol: exists finset separating
-- statement:
--   The Uni Sol construction uses the exists finset separating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimCoefficientsFiniteDetermining.lean#L10-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimCoefficientsFiniteDetermining.lean#L10-L46

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.UniSol

theorem GlobalTheory.CompanionTheory.CTFin.UniSol.exists_finset_separating {K : Type} (A : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ A] :
    ∃ S : Finset K, ∀ c ∈ A, (∀ κ ∈ S, c κ = 0) → c = 0 := by sorry

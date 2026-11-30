-- Prove2me | Theorems.hex_12.hex_b3.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_wh_conj
-- name    : GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:26:22.579129+00:00
-- url     : https://prove2.me/theorems/12b3b436-6846-5878-9d39-3c2f5b86c686
-- title:
--   Col Rec Proof: wh conj
-- statement:
--   The Col Rec Proof construction uses the wh conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L119-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L119-L134

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
open GlobalTheory.CompanionTheory.TyFin.ColRecProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_conj {ι : Type} [Fintype ι] [DecidableEq ι] (Φ : ι → ι → Prop) (E E' : ι → ι → K)
    (ψ₀ : AddChar K ℂ) (χ : GL ι K → ℂ) (hχ : ∀ x g, χ (x * g * x⁻¹) = χ g) (x : GL ι K)
    (hmem : ∀ u, x * u * x⁻¹ ∈ patSet K Φ ↔ u ∈ patSet K Φ)
    (hE : ∀ u ∈ patSet K Φ, patChar E' ψ₀ (x * u * x⁻¹) = patChar E ψ₀ u) :
    wh Φ E ψ₀ χ = wh Φ E' ψ₀ χ := by sorry

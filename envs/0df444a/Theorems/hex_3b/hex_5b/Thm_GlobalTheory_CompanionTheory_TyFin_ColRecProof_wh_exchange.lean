-- Prove2me | Theorems.hex_3b.hex_5b.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_wh_exchange
-- name    : GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_exchange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:26:24.482719+00:00
-- url     : https://prove2.me/theorems/3b5b4661-d430-5eb4-84f5-654aa3e2b70e
-- title:
--   Col Rec Proof: wh exchange
-- statement:
--   The Col Rec Proof construction uses the wh exchange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L363-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L363-L416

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

theorem GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_exchange {N k a : ℕ} (ha : a < k) (hk : k < N) {t : K} (ht : t ≠ 0) (ψ₀ : AddChar K ℂ)
    (χ : GL (Fin N) K → ℂ) (hψ : ψ₀ ≠ 1) (hχ : ∀ x g, χ (x * g * x⁻¹) = χ g) :
    wh (Dp N k (a + 1)) (Ea N k a t) ψ₀ χ = wh (rowPat N k a) (Ea N k a t) ψ₀ χ := by sorry

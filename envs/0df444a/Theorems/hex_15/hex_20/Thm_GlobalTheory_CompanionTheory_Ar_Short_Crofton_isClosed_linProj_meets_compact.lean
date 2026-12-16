-- Prove2me | Theorems.hex_15.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_isClosed_linProj_meets_compact
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.isClosed_linProj_meets_compact
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:17:11.74594+00:00
-- url     : https://prove2.me/theorems/1520805d-b9d5-5496-a0ec-1239fd7663bd
-- title:
--   Crofton: is Closed lin Proj meets compact
-- statement:
--   The Crofton construction uses the is Closed lin Proj meets compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MeasurableFibreCountOver.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MeasurableFibreCountOver.lean#L12-L29

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_12.hex_73.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
open TopologicalSpace
variable {m n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.isClosed_linProj_meets_compact {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K) :
    IsClosed {p : (Fin m → Fin n → ℂ) × EuclideanSpace ℂ (Fin m) | ∃ y ∈ K, linProj p.1 y = p.2} := by sorry

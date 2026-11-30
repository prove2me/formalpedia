-- Prove2me | Theorems.hex_08.hex_50.Thm_GlobalTheory_T_archimedean_value_bound
-- name    : GlobalTheory.T.archimedean_value_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:27.817016+00:00
-- url     : https://prove2.me/theorems/08502f43-b9f9-5fd5-923b-36416b6a2d02
-- title:
--   T: archimedean value bound
-- statement:
--   The T construction uses the archimedean value bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBoundStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArchimedeanValueBoundStatement.lean#L6-L7

import Mathlib
import Definitions.hex_75.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBound
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.archimedean_value_bound : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω) (d : ℕ), IsArithVar (mCoordIdeal y) d → Birational y → ∀ (A : HermLine ι) (q m : ℕ) (u : Ω), IsSmoothHerm A → 0 < q → 0 < m → (m : Ω) * u ^ q ∈ chartLatNm y A.a q → ∃ C : ℝ, ∀ z ∈ ptsOver ℂ (mCoordIdeal y), ∀ val : ℂ, HasVal y A.a u z val → ‖val‖ ≤ Real.exp C * A.h z := by sorry

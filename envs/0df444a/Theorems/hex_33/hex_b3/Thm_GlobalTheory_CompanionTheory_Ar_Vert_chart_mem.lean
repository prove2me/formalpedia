-- Prove2me | Theorems.hex_33.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Vert_chart_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Vert.chart_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:56:31.21653+00:00
-- url     : https://prove2.me/theorems/33b3c1c1-398f-5bad-8df0-b007dc821d96
-- title:
--   Vert: chart mem
-- statement:
--   The Vert construction uses the chart mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean#L181-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsVerticalBound.lean#L181-L215

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Vert
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Vert.chart_mem (y : (Σ k, ι k) → Ω) (hS : IsMultiHomogIdeal (mCoordIdeal y)) [CharZero Ω] {a : K → ℤ} {u : Ω}
    (hu : u ≠ 0) (H : GenUnit y a u) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    u * (∏ k, y ⟨k, c k⟩ ^ (-(a k))) ∈ satQ (chartRingZ y c).toSubring ∧
      (u * ∏ k, y ⟨k, c k⟩ ^ (-(a k)))⁻¹ ∈ satQ (chartRingZ y c).toSubring := by sorry

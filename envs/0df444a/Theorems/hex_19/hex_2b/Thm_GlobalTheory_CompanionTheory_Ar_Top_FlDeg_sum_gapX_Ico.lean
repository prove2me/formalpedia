-- Prove2me | Theorems.hex_19.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_sum_gapX_Ico
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.sum_gapX_Ico
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:08:37.402806+00:00
-- url     : https://prove2.me/theorems/192b8dd0-f71a-5393-8735-d48b21403640
-- title:
--   Fl Deg: sum gap X Ico
-- statement:
--   The Fl Deg construction uses the sum gap X Ico property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/WeightGapDeltaEqAntisymmetric.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/WeightGapDeltaEqAntisymmetric.lean#L22-L40

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_e8.hex_07.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_WeightGapDeltaEqAntisymmetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.sum_gapX_Ico {Ψ : Type} {N : ℕ} (τ : Ψ) {a b : Fin N} (hab : a ≤ b) :
    ∑ s ∈ Finset.Ico a b, PB.gapX (τ, s) = X (τ, a) - X (τ, b) := by sorry

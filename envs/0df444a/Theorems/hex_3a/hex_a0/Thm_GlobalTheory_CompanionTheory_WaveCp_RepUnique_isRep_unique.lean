-- Prove2me | Theorems.hex_3a.hex_a0.Thm_GlobalTheory_CompanionTheory_WaveCp_RepUnique_isRep_unique
-- name    : GlobalTheory.CompanionTheory.WaveCp.RepUnique.isRep_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:20:49.842328+00:00
-- url     : https://prove2.me/theorems/3aa0b873-2e9e-5fca-a3e0-70022f17a160
-- title:
--   Rep Unique: is Rep unique
-- statement:
--   The Rep Unique construction uses the is Rep unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsRepUnique.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsRepUnique.lean#L15-L23

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_1f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRepUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.RepUnique

theorem GlobalTheory.CompanionTheory.WaveCp.RepUnique.isRep_unique : ∀ {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (b b' : Mat n → V) (y : Lp V 2 μ), ContinuousOn b (GLs n) → ContinuousOn b' (GLs n) → IsRep μ b y → IsRep μ b' y → ∀ x ∈ GLs n, b x = b' x := by sorry

-- Prove2me | Theorems.hex_3a.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_LowerAny_lamDeg_lower
-- name    : GlobalTheory.CompanionTheory.Ar.LowerAny.lamDeg_lower
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:30:29.516274+00:00
-- url     : https://prove2.me/theorems/3ab71641-52dc-5d6e-a121-f6116e641109
-- title:
--   Lower Any: lam Deg lower
-- statement:
--   The Lower Any construction uses the lam Deg lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/WeightedFlagDegreeLowerBound.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/WeightedFlagDegreeLowerBound.lean#L94-L101

import Mathlib
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_96.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormDegreeStepZero
import Definitions.hex_74.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeLeRankMulSlopeStatement
import Definitions.hex_a2.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeightedFlagDegreeLowerBound
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LowerAny

theorem GlobalTheory.CompanionTheory.Ar.LowerAny.lamDeg_lower : ∀ (K : Type) [Field K] [NumberField K] (E : HermitianBundle.{0} K) (Ψ : Type) [Fintype Ψ] (j k : ℕ) (A : FlagPair E Ψ (j + 1) (k + 1)) (lam : Ψ → Fin (j + 1 + (k + 1)) → ℝ) (Λ μ C : ℝ), (∀ τ, Antitone (lam τ)) → (∀ τ i, |lam τ i| ≤ Λ) → 0 ≤ μ → E.slopeMax ≤ (μ : EReal) → (∀ τ, |A.flatDeg τ| ≤ C) → -(Fintype.card Ψ * (2 * Λ * (j + 1 + (k + 1)) * μ + Λ * C)) ≤ A.lamDeg lam := by sorry

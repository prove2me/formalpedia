-- Prove2me | Theorems.hex_0b.hex_ed.Thm_GlobalTheory_CompanionTheory_TraceProj_exists_coeff
-- name    : GlobalTheory.CompanionTheory.TraceProj.exists_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:53.677814+00:00
-- url     : https://prove2.me/theorems/0beda3fd-f3fe-4dd1-ab64-ed1f10bb35d0
-- title:
--   Trace Proj: exists coeff
-- statement:
--   The Trace Proj construction uses the exists coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenProjectorFieldEmbedding.lean#L48-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenProjectorFieldEmbedding.lean#L48-L74

import Mathlib
import Definitions.hex_de.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenProjectorFieldEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceProj

theorem GlobalTheory.CompanionTheory.TraceProj.exists_coeff (E : Type) [Field E] [NumberField E] (K : Type) [Field K] [CharZero K]
    (σ : 𝓞 E →+* K) {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ (𝓞 E)) (B : Basis ι ℚ E)
    (hB : ∀ i, B i = algebraMap (𝓞 E) E (b i)) :
    ∃ c : ι → K, ∑ k, c k * σ (b k) = 1 ∧
      ∀ (a : 𝓞 E) (l : ι), ∑ k, ((b.repr (a * b k) l : ℤ) : K) * c k = σ a * c l := by sorry

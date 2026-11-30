-- Prove2me | Theorems.hex_3a.hex_f0.Thm_GlobalTheory_CompanionTheory_TraceProj_sum_repr_smul_dual
-- name    : GlobalTheory.CompanionTheory.TraceProj.sum_repr_smul_dual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:48.054206+00:00
-- url     : https://prove2.me/theorems/3af0a9ea-3cfc-49b5-b885-ed028a00b47a
-- title:
--   Trace Proj: sum repr smul dual
-- statement:
--   The Trace Proj construction uses the sum repr smul dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenProjectorFieldEmbedding.lean#L16-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenProjectorFieldEmbedding.lean#L16-L46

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

theorem GlobalTheory.CompanionTheory.TraceProj.sum_repr_smul_dual (E : Type) [Field E] [NumberField E] {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ (𝓞 E)) (B D : Basis ι ℚ E)
    (hB : ∀ i, B i = algebraMap (𝓞 E) E (b i))
    (hD : ∀ i j, Algebra.traceForm ℚ E (D j) (B i) = if i = j then 1 else 0)
    (hrepr : ∀ (x : E) (k : ι), D.repr x k = Algebra.traceForm ℚ E x (B k))
    (a : 𝓞 E) (l : ι) :
    ∑ k, ((b.repr (a * b k) l : ℤ) : E) * D k = algebraMap (𝓞 E) E a * D l := by sorry

-- Prove2me | Theorems.hex_03.hex_1e.Thm_OracleDistill_lemma_12
-- name    : OracleDistill.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:45:27.498545+00:00
-- url     : https://prove2.me/theorems/031e4977-16fe-578b-adba-2b5d32f7f9df
-- title:
--   Lemma 12 — aggregation error ≤ 2√Pr[v(H) ≠ f(x)]
-- statement:
--   (Aggregation error as a classical probability; arXiv:2609.31596v1, Lemma 12, p. 40). Let `H ∈ {0,1}^L` be a random hit pattern with i.i.d. Bernoulli entries, `Pr[H_l = 1] = η`. Then for all `x, y, f, τ`, `ϵ_agg(x, y; f, τ) ≤ 2√(Pr[v(H) ≠ f(x)])` (B35). The seed is a unit vector, `η = |⟨0^n|Θ_s⟩|²`, and the threshold `w*` is arbitrary.
--
--   Differences from the source:
--   - encoding: Pr[v(H) ≠ f(x)] for i.i.d. Bernoulli(η) hits → mismatchProb η w f x τ = ∑_{h : v(h) ≠ f(x)} η^{|h|}(1−η)^{L−|h|}; the seed is a unit vector; reason: the law of H written out; same instances
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 12, p. 40

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 12** (Aggregation error as a classical probability; arXiv:2609.31596v1, Lemma 12, p. 40).
Let `H ∈ {0,1}^L` be a random hit pattern with i.i.d. Bernoulli entries, `Pr[H_l = 1] = η`. Then for
all `x, y, f, τ`, `ϵ_agg(x, y; f, τ) ≤ 2√(Pr[v(H) ≠ f(x)])` (B35).

The seed is a unit vector, `η = |⟨0^n|Θ_s⟩|²`, and the threshold `w*` is arbitrary. -/
theorem lemma_12 {n m L : ℕ} (Θs : Bits n → ℂ) (hΘ : IsUnitVec Θs) (w : ℝ) (f : Bits n → Bits m)
    (x : Bits n) (y : Bits m) (τ : Fin L → Bits m) :
    epsAgg Θs L w f x y τ ≤ 2 * Real.sqrt (mismatchProb (matchedPower Θs) w f x τ) := by sorry

end OracleDistill

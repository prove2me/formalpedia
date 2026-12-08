-- Prove2me | Theorems.hex_2e.hex_99.Thm_OracleDistill_lemma_49
-- name    : OracleDistill.lemma_49
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:56.691571+00:00
-- url     : https://prove2.me/theorems/2e9927f1-7bd4-5235-970a-0269a574fa15
-- title:
--   Lemma 49 — first-order product formula for the noisy continuous-time oracle
-- statement:
--   (Product formula for the continuous-time i.i.d.-depolarizing oracle; arXiv:2609.31596v1, Lemma 49, p. 101). For every `θ ≥ 0` and `Γ ≥ 0`, the continuous-time i.i.d.-depolarizing oracle `e^{θL_f}` (H4) is within diamond distance `δ_ct` of the fractional oracle followed by one layer of i.i.d. depolarizing noise, `‖e^{θL_f} − D_{p(θ)}^{⊗(n+m)} ∘ O_f(θ)‖⋄ ≤ δ_ct` (H23), `δ_ct = 2m(n+m)Γθ²/3`, `p(θ) = (3/4)(1 − e^{−4Γθ/3})` (H24).
--
--   Differences from the source: none.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 49, p. 101

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 49** (Product formula for the continuous-time i.i.d.-depolarizing oracle;
arXiv:2609.31596v1, Lemma 49, p. 101). For every `θ ≥ 0` and `Γ ≥ 0`, the continuous-time
i.i.d.-depolarizing oracle `e^{θL_f}` (H4) is within diamond distance `δ_ct` of the fractional oracle
followed by one layer of i.i.d. depolarizing noise,
`‖e^{θL_f} − D_{p(θ)}^{⊗(n+m)} ∘ O_f(θ)‖⋄ ≤ δ_ct` (H23),
`δ_ct = 2m(n+m)Γθ²/3`, `p(θ) = (3/4)(1 − e^{−4Γθ/3})` (H24). -/
theorem lemma_49 {n m : ℕ} (f : Bits n → Bits m) (θ Γ : ℝ) (hθ : 0 ≤ θ) (hΓ : 0 ≤ Γ) :
    dnorm (ctOracle f Γ θ -
        iidOn (depol (3 / 4 * (1 - Real.exp (-(4 * Γ * θ / 3))))) n m ∘ₗ fracOracle f θ) ≤
      2 * m * (n + m) * Γ * θ ^ 2 / 3 := by sorry

end OracleDistill

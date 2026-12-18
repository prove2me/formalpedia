-- Prove2me | Theorems.hex_21.hex_9a.Thm_OracleDistill_lemma_48
-- name    : OracleDistill.lemma_48
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:55.170553+00:00
-- url     : https://prove2.me/theorems/219ac205-885a-556b-89e1-6fa8e10edb3f
-- title:
--   Lemma 48 — stage 1 on a two-sided noisy fractional query: error 4m(n+m)pθθ/3
-- statement:
--   (Stage 1 on one two-sided i.i.d.-depolarizing fractional oracle query; arXiv:2609.31596v1, Lemma 48, p. 98). For every `θ ≥ 0` and `p_θ ∈ [0, 1]`, applying stage 1 to the two-sided i.i.d.-depolarizing fractional oracle `Õ_f(θ)` (H2) leaves an i.i.d.-dephasing fractional oracle up to error `δ_frac`: `‖Rec_rep^{⊗(n+m)} ∘ (Õ_f(θ) ⊗ I) ∘ Enc_rep^{⊗(n+m)} − (D^Z_q)^{⊗(n+m)} ∘ O_f(θ)‖⋄ ≤ δ_frac` (H9), `δ_frac = 4m(n+m)p_θθ/3`, `q = (4p_θ/3)(1 − 2p_θ/3)` (H10).
--
--   Differences from the source: none.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 48, p. 98

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 48** (Stage 1 on one two-sided i.i.d.-depolarizing fractional oracle query;
arXiv:2609.31596v1, Lemma 48, p. 98). For every `θ ≥ 0` and `p_θ ∈ [0, 1]`, applying stage 1 to the
two-sided i.i.d.-depolarizing fractional oracle `Õ_f(θ)` (H2) leaves an i.i.d.-dephasing fractional
oracle up to error `δ_frac`:
`‖Rec_rep^{⊗(n+m)} ∘ (Õ_f(θ) ⊗ I) ∘ Enc_rep^{⊗(n+m)} − (D^Z_q)^{⊗(n+m)} ∘ O_f(θ)‖⋄ ≤ δ_frac` (H9),
`δ_frac = 4m(n+m)p_θθ/3`, `q = (4p_θ/3)(1 − 2p_θ/3)` (H10). -/
theorem lemma_48 {n m : ℕ} (f : Bits n → Bits m) (θ pθ : ℝ) (hθ : 0 ≤ θ) (hp0 : 0 ≤ pθ)
    (hp1 : pθ ≤ 1) :
    dnorm (stage1All n m (twoSidedFrac f θ pθ) -
        iidOn (dephase (4 * pθ / 3 * (1 - 2 * pθ / 3))) n m ∘ₗ fracOracle f θ) ≤
      4 * m * (n + m) * pθ * θ / 3 := by sorry

end OracleDistill

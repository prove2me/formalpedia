-- Prove2me | Theorems.hex_3c.hex_62.Thm_SelectionBiasReg_claim_E_1
-- name    : SelectionBiasReg.claim_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:23.935555+00:00
-- url     : https://prove2.me/theorems/3c629eaa-d319-5820-b181-d56372485c4e
-- title:
--   Claim E.1 — the IPW score has mean zero at $\beta^\star$
-- statement:
--   Under Appendix E's model and Assumptions 4–6, $E[\psi'(X,Y,D,s(X,Y),\beta^\star)]=0$, where $\psi'=\frac{D}{s(X,Y)}X(Y-X^\top\beta)$.
--
--   Differences from the source:
--   - encoding: Assumption 4 exogeneity $E[\xi\mid X=x]=0$ → $E\xi=0$ with $X\perp\xi$; reason: equivalent under Definition 4's independence
--   - encoding: $\beta^\star$ defined by (23) → $\beta^\star$ the parameter of model (22); reason: under Assumptions 4–5 the two coincide (p. 63)
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Claim E.1, p. 64

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Definitions.hex_b7.hex_d4.Def_SelectionBiasReg_IPW

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Claim E.1** (Kher, Lee, Mehrotra and Zampetakis, arXiv:2609.38608v1, Claim E.1, p. 64).
`E[ψ′(X, Y, D, s(X, Y), β⋆)] = 0`, where `ψ′(X, Y, D, s, β) = (D/s) X (Y − X⊤β)` is the IPW score
(25).

**Formalization Note.** The model is Appendix E's instance of Definition 4 (`IPWDraw`:
`X ⊥ ξ`, `U ∼ Unif(0, 1)` independent of `(X, ξ)`, `Y = X⊤β⋆ + ξ`, `D = 1{U ≤ s(X, Y)}`) under the
section's standing Assumptions 4 (exogeneity and finite, positive variance), 5 (`E[XX⊤]`
well-defined and positive definite) and 6 (overlap `s ≥ α > 0`). `β⋆` is the parameter of (22),
which is the target (23). The expectation is the Bochner integral of an integrable vector. -/
theorem claim_E_1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : Ω → Rd d) (ξ U : Ω → ℝ) (s : Rd d → ℝ → ℝ) (β : Rd d) (α : ℝ)
    (hdraw : IPWDraw P X ξ U) (hs : IsSelector s) (h4 : Assumption4 P ξ)
    (h5 : Assumption5 P X) (h6 : Assumption6 s α) :
    ∫ ω, (ipwD s β X ξ U ω / s (X ω) (ipwY β X ξ ω) *
        (ipwY β X ξ ω - inner ℝ (X ω) β)) • X ω ∂P = 0 := by sorry

end SelectionBiasReg

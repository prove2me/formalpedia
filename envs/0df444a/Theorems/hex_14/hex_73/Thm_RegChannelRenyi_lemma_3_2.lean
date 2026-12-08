-- Prove2me | Theorems.hex_14.hex_73.Thm_RegChannelRenyi_lemma_3_2
-- name    : RegChannelRenyi.lemma_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:55:22.185482+00:00
-- url     : https://prove2.me/theorems/1473a90b-b698-5408-807a-1f9d37ced5fe
-- title:
--   Lemma 3.2 (variational expression): C_s(E,F) = D^∞_{1/(1−s)}(E‖F) for s ∈ (0,1) and C_0(E,F) = D^∞(E‖F)
-- statement:
--   Let $E,F\in\mathrm{CPTP}(A,B)$. Then $C_s(E,F)=D^\infty_{\frac1{1-s}}(E\|F)$ for every $s\in(0,1)$, and $C_0(E,F)=D^\infty(E\|F)$ (15).
--
--   Differences from the source:
--   - encoding: values in [−∞, +∞] → EReal (+∞ = ⊤); reason: Lean convention; same values
--   - encoding: suprema over finite reference systems R of unrestricted dimension and pure inputs |ψ⟩_RA → R = ℂ^{k+1} for k : ℕ and unit vectors ψ on Fin (k+1) × a; reason: every finite-dimensional R is isomorphic to some ℂ^{k+1}; R = 0 contributes nothing
--   - encoding: D^∞_α = lim_n (1/n) D_α(E^{⊗n}‖F^{⊗n}) = sup_{n≥1} (8) → defined as sup_{n≥1}; reason: the paper states the limit equals the supremum (Fekete); the definition uses the stated value
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Lemma 3.2, p. 3

import Mathlib
import Definitions.hex_2c.hex_8d.Def_RegChannelRenyi_Variational

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology

noncomputable section

namespace RegChannelRenyi

/-- Lemma 3.2 (arXiv:2609.29885v1, p. 3): for `E, F ∈ CPTP(A,B)`,
`C_s(E,F) = D^∞_{1/(1−s)}(E‖F)` for `s ∈ (0,1)` and `C_0(E,F) = D^∞(E‖F)` (15). -/
theorem lemma_3_2 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E F : MatrixMap a b ℂ)
    (hE : IsCPTP E) (hF : IsCPTP F) :
    (∀ s : ℝ, 0 < s → s < 1 → Cvar E F s = regDiv (1 / (1 - s)) E F) ∧
      Cvar E F 0 = regRelEnt E F := by sorry

end RegChannelRenyi

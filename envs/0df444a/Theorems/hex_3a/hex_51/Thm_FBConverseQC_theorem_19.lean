-- Prove2me | Theorems.hex_3a.hex_51.Thm_FBConverseQC_theorem_19
-- name    : FBConverseQC.theorem_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:22.342606+00:00
-- url     : https://prove2.me/theorems/3a514820-1f8c-5e02-9b00-bb97f9ec4009
-- title:
--   Theorem 19 (Unassisted converse): $\log M_\epsilon(\mathcal E,\rho_A)\le I^{\Omega}_\epsilon(\mathcal E,\rho_A)$ for every class $\Omega\supseteq\mathbf L$
-- statement:
--   Let $\Omega$ be any class of operations containing $\mathbf L$, $\mathcal E\in\mathrm{ops}(A\to B)$, $\epsilon\le1$ (a code forces $\epsilon\ge0$), and let $Z$ be an unassisted $(M,\epsilon,\rho_A)$ code for $\mathcal E$. Then
--   $$M\cdot\beta^{\Omega}_\epsilon(\mathcal E,\rho_A)\le1\qquad\text{and}\qquad M\cdot\inf_{\rho'_A}\beta^{\Omega}_\epsilon(\mathcal E,\rho'_A)\le1$$
--   (in the extended reals), i.e. $\log M\le I^\Omega_\epsilon(\mathcal E,\rho_A)$ (45) and $\log M\le\sup_{\rho'_A}I^\Omega_\epsilon(\mathcal E,\rho'_A)$ (46) for every such code.
--
--   Differences from the source:
--   - encoding: log M_ϵ(E, ρ_A) ≤ I^Ω_ϵ(E, ρ_A) and log M_ϵ(E) ≤ max_ρ I^Ω_ϵ(E, ρ), for the largest M → M · β^Ω_ϵ(E, ρ_A) ≤ 1 and M · inf_ρ′ β^Ω_ϵ(E, ρ′) ≤ 1 in EReal for every unassisted (M, ϵ, ρ_A) code; reason: I = −log β; per-code form of "largest M"; product form equivalent and true at β = 0
--   - reading: max_{ρ_A ∈ states(A)} I^Ω_ϵ(E, ρ_A) in (46) → supremum / infimum (⨆ / ⨅); reason: attainment is not established at this point of the paper; the supremum is the value of the maximum whenever it is attained
--   - reading: "any class of operations Ω containing L" → an arbitrary predicate Ω on bipartite maps with ClassContains Ω classL; reason: the literal reading; no other property of Ω is used (the code’s test lies in T^L ⊆ T^Ω)
--   - encoding: ϵ ∈ [0,1] (an error probability) → hypothesis ϵ ≤ 1 only; reason: 0 ≤ ϵ follows from the code hypothesis (the error probability 1 − Pr(Ŵ = W) of a code is ≥ 0), so it is not repeated (trap 36); same instances
--   - encoding: β^Ω_ϵ (Definition 3), an infimum that is +∞ when no measurement operation of Ω exists → an EReal-valued infimum; reason: Lean convention; a real infimum would give the junk value 0 on an empty set; same values on every instance of the paper
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Theorem 19 (Unassisted converse), p. 5

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting
import Definitions.hex_8d.hex_8a.Def_FBConverseQC_Codes

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Theorem 19 (Unassisted converse), p. 5, Eqs. (45)-(46): for any class of
operations `Ω` containing `L`, `log M_ϵ(E, ρ_A) ≤ I^Ω_ϵ(E, ρ_A)` and
`log M_ϵ(E) ≤ max_{ρ_A} I^Ω_ϵ(E, ρ_A)`; stated for every unassisted `(M, ϵ, ρ_A)` code in the
multiplicative form `M · β^Ω_ϵ(E, ρ_A) ≤ 1` (in `EReal`). -/
theorem theorem_19 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b]
    (Ω : OpClass) (hΩ : ClassContains Ω classL)
    (E : QMap a b) (hE : IsCPTP E) (ϵ : ℝ) (hϵ1 : ϵ ≤ 1) (ρ : Matrix a a ℂ) (M : ℕ)
    (C : UCode a b M) (hC : C.IsCodeFor E ϵ ρ) :
    ((M : ℝ) : EReal) * betaChan Ω ϵ E ρ ≤ 1 ∧
      ((M : ℝ) : EReal) * (⨅ ρ' : {ρ' : Matrix a a ℂ // IsState ρ'}, betaChan Ω ϵ E ρ'.1) ≤ 1 := by sorry

end FBConverseQC

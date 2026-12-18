-- Prove2me | Theorems.hex_43.hex_68.Thm_DisjointSubsys_eq_3_1
-- name    : DisjointSubsys.eq_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:41.889346+00:00
-- url     : https://prove2.me/theorems/43681975-38c3-5c34-8b87-00e02ba46998
-- title:
--   Eq. (3.1) — Hölder and Markov: $\Pr[D(\rho_A,I_A/D_A)\ge\delta]\le(D_A\,\mathbb E\operatorname{tr}\rho_A^2-1)/(4\delta^2)$
-- statement:
--   Let $n$ be even, $q\ge2$, $A$ a set of sites with $D_A=q^{|A|}$, $|\varphi\rangle$ a unit vector, $t$ a depth and $\delta>0$.
--
--   1. For every unitary $U$: if $D\big(\rho_A(U),I_A/D_A\big)\ge\delta$ then $D_A\operatorname{tr}\big(\rho_A(U)^2\big)-1\ge4\delta^2$ (the chain of Hölder's inequality $\tfrac12\|X\|_1\le\tfrac{\sqrt{D_A}}2\|X\|_2$ and $D_A\|\rho_A-I_A/D_A\|_2^2=D_A\operatorname{tr}\rho_A^2-1$).
--   2. (Eq. (3.1))
--   $$\Pr_{U_t\sim\nu_t}\Big(D\big(\rho_A(U_t),\tfrac{I_A}{D_A}\big)\ge\delta\Big)\le\frac{D_A\,\mathbb E_{U_t\sim\nu_t}\operatorname{tr}\big(\rho_A(U_t)^2\big)-1}{4\delta^2}.$$
--
--   Differences from the source:
--   - generalization: A a subsystem made of m disjoint parts → A an arbitrary set of sites; reason: the chain uses only that ρ_A is a density matrix on a D_A-dimensional space; the paper's subsystems are particular sets of sites
--   - encoding: the chain of event equalities and inclusions under Pr → conjunct 1 states the composite event inclusion pointwise for every unitary U; reason: an inclusion of events holding for every U is the same content as the chain's inclusion of the events
--   - encoding: probabilities and expectations over U_t ∼ ν_t, ν_t the law of the depth-t brickwork circuit → the gate law gateLaw q n t (independent Haar gates on U(q²), product measure) and the circuit brickwork g; reason: ν_t is by Definition 1 the pushforward of this product measure under g ↦ brickwork g; Pr/E over U_t ∼ ν_t equal Pr/E over g of the same event/integrand composed with brickwork
-- source:
--   Fan, Hunter-Jones, Karch, Kum, Mittal, Quantum Complexity Dynamics for Disjoint Subsystems, arXiv:2609.00126v1, Eq. (3.1), p. 22

import Mathlib
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States
import Definitions.hex_43.hex_7c.Def_DisjointSubsys_Brickwork

noncomputable section

namespace DisjointSubsys

open Matrix MeasureTheory

/-- **Eq. (3.1)** (arXiv:2609.00126v1, p. 22). For `n` (even) qudits of local dimension `q ≥ 2`,
any subsystem `A` with `D_A = q^{|A|}`, any unit initial vector `φ`, any depth `t` and any
`δ > 0`:
1. (Hölder chain, for every unitary `U`) `D(ρ_A(U), I_A/D_A) ≥ δ` implies
   `D_A tr(ρ_A(U)²) − 1 ≥ 4δ²`;
2. (Markov) `Pr_{U_t ∼ ν_t}[D(ρ_A(U_t), I_A/D_A) ≥ δ] ≤ (D_A E_{U_t∼ν_t} tr(ρ_A(U_t)²) − 1)/(4δ²)`. -/
theorem eq_3_1 (q n t : ℕ) (hq : 2 ≤ q) (hn : Even n) (A : Finset (Fin n))
    (φ : Config q n → ℂ) (hφ : IsUnitVec φ) (δ : ℝ) (hδ : 0 < δ) :
    (∀ U ∈ Matrix.unitaryGroup (Config q n) ℂ,
      δ ≤ traceDistance (rhoA A U φ) (maxMixed (A → Fin q)) →
        4 * δ ^ 2 ≤ (Fintype.card (A → Fin q) : ℝ) * purity (rhoA A U φ) - 1) ∧
    (gateLaw q n t {g | δ ≤ traceDistance (rhoA A (brickwork g) φ) (maxMixed (A → Fin q))}).toReal ≤
      ((Fintype.card (A → Fin q) : ℝ) * (∫ g, purity (rhoA A (brickwork g) φ) ∂gateLaw q n t) - 1) /
        (4 * δ ^ 2) := by sorry

end DisjointSubsys

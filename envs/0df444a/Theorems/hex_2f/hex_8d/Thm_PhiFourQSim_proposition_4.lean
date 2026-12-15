-- Prove2me | Theorems.hex_2f.hex_8d.Thm_PhiFourQSim_proposition_4
-- name    : PhiFourQSim.proposition_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:09.155665+00:00
-- url     : https://prove2.me/theorems/2f8d9109-897e-5f81-beef-7b209697a37c
-- title:
--   Proposition 4 — for $m_0^2\le0<\lambda_0$ and $\langle H\rangle\le E$: the bounds (51) on $\langle\phi(x)^2\rangle$ and (52) on $\langle\pi(x)^2\rangle$
-- statement:
--   Let $H$ be the lattice $\phi^4$ Hamiltonian of Eq. (15) on a finite lattice $\Omega$ with spacing $a>0$ in $d$ dimensions, with bare parameters $m_0^2\le0$ and $\lambda_0>0$, Hermitian field operators $\phi(x),\pi(x)$ and any real finite-difference stencil. Let $E\in\mathbb R$ and let $\psi$ be any state with $\langle\psi|H|\psi\rangle\le E$. Then for every $x\in\Omega$,
--   $$\langle\psi|\phi(x)^2|\psi\rangle\le-\frac{24m_0^2}{\lambda_0}+\sqrt{\frac{36m_0^4}{\lambda_0^2}+\frac{24}{\lambda_0a^d}\Big(E+\frac{3(\mathcal V-a^d)m_0^4}{2\lambda_0}\Big)}\quad(51),$$
--   $$\langle\psi|\pi(x)^2|\psi\rangle\le\frac{2}{a^d}\Big(E+\frac{3\mathcal Vm_0^4}{2\lambda_0}\Big)\quad(52),$$
--   where $\mathcal V=|\Omega|a^d$ is the physical volume. (The radicand in (51) is nonnegative whenever the hypotheses hold.)
--
--   Differences from the source:
--   - generalization: Ω = aℤ^d_L̂, the L̂×…×L̂ periodic lattice (p. 5) → any finite type Ω of sites; reason: the statement and proof use Ω only as a finite index set; the periodic lattice Fin d → ZMod L̂ is a Fintype, so the Lean statement specializes to it
--   - generalization: ∇_aφ a finite-difference operator, not further specified (p. 5) → (∇_aφ)²(x) = Σ_j (Σ_y c(x,j,y) φ(y))² for an arbitrary real stencil c : Ω → Fin d → Ω → ℝ; reason: every finite difference of the field is a real linear combination of the φ(y); the nearest-neighbour difference (φ(x+ae_j) − φ(x))/a (PhiFourQSim.nearestNeighbourStencil) is one choice of c
--   - generalization: φ(x), π(x) Hermitian operators on wavefunctions ψ(φ_1,…,φ_V) with [φ(x), π(y)] = i a^{-d} δ_{x,y} 1 (Eq. (2), p. 5; Eq. (26), p. 22) → φ x, π x any symmetric ℂ-linear maps K → K on a complex inner-product space K; the commutation relation (2) is not assumed; reason: the proof never uses (2); the paper's model (multiplication by φ_x and −i a^{-d} ∂/∂φ_x on Schwartz functions in L²(ℝ^Ω), which satisfy (2) there) is an instance
--   - reading: a state |ψ⟩ of the field with ⟨ψ|H|ψ⟩ ≤ E, and the expectation values ⟨ψ|φ(x)²|ψ⟩, ⟨ψ|π(x)²|ψ⟩ → a unit vector ψ in the common invariant domain K of the field operators; ⟨ψ|A|ψ⟩ = Re ⟪ψ, Aψ⟫ (PhiFourQSim.expect); reason: the paper does not specify operator domains; ⟨ψ|H|ψ⟩ and the moments are defined for ψ in such a domain, states are normalized (p. 22), and ⟪ψ, Aψ⟫ is real for symmetric A, so the real part loses nothing
--   - encoding: m_0² (a real bare parameter that may be ≤ 0), m_0⁴, 4! → m0sq : ℝ, m0sq ^ 2, 24; reason: Lean convention; m_0² is a parameter, not the square of a real number; same instances
--   - encoding: V, 'the physical volume' → physVol Ω a d = card Ω · a^d; reason: the physical volume is the number of sites times a^d (p. 11: V = 𝒱/a^d); same instances
-- source:
--   arXiv:1111.3633v2, Proposition 4, p. 26

import Mathlib
import Definitions.hex_a9.hex_c7.Def_PhiFourQSim_physVol
import Definitions.hex_9d.hex_c5.Def_PhiFourQSim_expect
import Definitions.hex_f0.hex_24.Def_PhiFourQSim_hamiltonian

set_option autoImplicit false

namespace PhiFourQSim

/-- **Proposition 4** (arXiv:1111.3633v2, Proposition 4, p. 26). Let `H` be the lattice φ⁴
Hamiltonian of Eq. (15) with `m₀² ≤ 0` and `λ₀ > 0`, and let `ψ` be a state with
`⟨ψ|H|ψ⟩ ≤ E`. Then for every site `x`,
`⟨ψ|φ(x)²|ψ⟩ ≤ −24m₀²/λ₀ + √(36m₀⁴/λ₀² + (24/(λ₀a^d))(E + 3(𝒱 − a^d)m₀⁴/(2λ₀)))` (51) and
`⟨ψ|π(x)²|ψ⟩ ≤ (2/a^d)(E + 3𝒱m₀⁴/(2λ₀))` (52), where `𝒱 = card Ω · a^d` is the physical volume.

**Formalization Note** As in Proposition 3: any finite site type `Ω`, any real finite-difference
stencil `c`, symmetric field operators on a common invariant domain `K`, the canonical commutation
relations not assumed, a state is a unit vector, `⟨ψ|A|ψ⟩ = Re ⟪ψ, Aψ⟫`, `m₀⁴ = m0sq ^ 2`. The
radicand of (51) is nonnegative whenever the hypotheses hold (by Eq. (55)), so `Real.sqrt` is never
clamped. The printed constant `−24m₀²/λ₀` is kept (the proof's quadratic formula gives the sharper
`−6m₀²/λ₀`, and `−24m₀²/λ₀ ≥ −6m₀²/λ₀` since `m₀² ≤ 0`). -/
theorem proposition_4 {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (a : ℝ) (d : ℕ) (m0sq lam0 E : ℝ) (ha : 0 < a) (hm : m0sq ≤ 0) (hlam : 0 < lam0)
    (φ π : Ω → K →ₗ[ℂ] K) (hφ : ∀ x, (φ x).IsSymmetric) (hπ : ∀ x, (π x).IsSymmetric)
    (c : Ω → Fin d → Ω → ℝ) (ψ : K) (hψ : ‖ψ‖ = 1)
    (hE : expect (hamiltonian a d m0sq lam0 φ π c) ψ ≤ E) (x : Ω) :
    expect (φ x ^ 2) ψ ≤
      -(24 * m0sq / lam0) +
        Real.sqrt (36 * m0sq ^ 2 / lam0 ^ 2 +
          24 / (lam0 * a ^ d) * (E + 3 * (physVol Ω a d - a ^ d) * m0sq ^ 2 / (2 * lam0))) ∧
    expect (π x ^ 2) ψ ≤ 2 / a ^ d * (E + 3 * physVol Ω a d * m0sq ^ 2 / (2 * lam0)) := by sorry

end PhiFourQSim

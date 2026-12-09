-- Prove2me | Theorems.hex_1a.hex_98.Thm_SelfTestG5_lemma_D_2
-- name    : SelfTestG5.lemma_D_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T03:37:51.288621+00:00
-- url     : https://prove2.me/theorems/1a98a816-c2af-5f01-9d39-09011eab0f8a
-- title:
--   Lemma D.2 — the zero-loss identities (D.3)–(D.5) of the fixed circuit hold in every commuting-operator representation
-- statement:
--   Let $H$ be any complex Hilbert space (no finite-dimensionality), $a_{xa}$, $b_{yb}$ projections on $H$ with $\sum_aa_{xa}=I$, $\sum_bb_{yb}=I$, $a_{xa}a_{xc}=0$ ($a\neq c$), $b_{yb}b_{yd}=0$ ($b\neq d$), $[a_{xa},b_{yb}]=0$ (a representation of the universal algebra $\mathcal A$), and $\Omega$ a unit vector with $\langle\Omega,h_{\mathrm{loss}}\Omega\rangle=0$ (D.2). Form the joint isometry column $V$ by multiplying the commuting coefficients of $V_A$ and $V_B$. Then, for every label,
--
--   $$(\Psi_\star\otimes I)V\Omega=V\Omega\ \text{(D.3)},\qquad[Va_{xa}-(A^\star_{xa}\otimes I)V]\Omega=0\ \text{(D.4)},\qquad[Vb_{yb}-(I\otimes B^\star_{yb}\otimes I)V]\Omega=0\ \text{(D.5)},$$
--
--   with $\Psi_\star=|\psi_\star\rangle\langle\psi_\star|$ acting on the two extracted registers.
--
--   Differences from the source:
--   - generalization: a state $\omega$ on $\mathcal A$ with $\omega(h_{\mathrm{loss}})=0$ and its GNS representation $(\pi,H,\Omega)$ → every commuting projective representation on any complex Hilbert space with a unit vector $\Omega$ satisfying $\langle\Omega,h_{\mathrm{loss}}\Omega\rangle=0$; reason: every GNS triple is such a representation; conversely each identity has the form $p(a,b)\Omega=0$ and depends only on the state $\omega(\cdot)=\langle\Omega,\cdot\,\Omega\rangle$, so the two statements are equivalent and the universal C*-algebra need not be built
--   - encoding: (D.3) $(\Psi_\star\otimes I)V\Omega=V\Omega$; $V\Omega\in\mathbb C^5\otimes\mathbb C^5\otimes(\text{flags}\otimes H)$ → $\exists\chi:\{0,1,2\}\to H$ with $(V\Omega)(i,j,f)=\psi_\star(i,j)\chi_f$; $V\Omega$ as its coefficient family $c_A(i,f)c_B(j)\Omega$; (D.4)/(D.5) coefficientwise; reason: a vector is fixed by $\Psi_\star\otimes I$ iff it is $|\psi_\star\rangle\otimes\chi$
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Lemma D.2, p. 29

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Lemma D.2** (arXiv:2609.24349v1, p. 29), for every commuting-operator representation. Let
`H` be any complex Hilbert space (no finite dimension), `a_xa`, `b_yb` projections on `H` with
`Σ_a a_xa = I`, `Σ_b b_yb = I`, `a_xa a_xc = 0` (`a ≠ c`), `b_yb b_yd = 0` (`b ≠ d`) and
`[a_xa, b_yb] = 0`, and `Ω` a unit vector with `⟨Ω, h_loss Ω⟩ = 0` (D.2). With `V` the joint
isometry column of the fixed circuit (coefficients `c_A(i, f) c_B(j)` of (B.10)):
(D.3) `(Ψ⋆ ⊗ I)VΩ = VΩ`, i.e. `VΩ = |ψ⋆⟩ ⊗ χ` for some `χ`;
(D.4) `[V a_xa − (A⋆_xa ⊗ I)V]Ω = 0`; (D.5) `[V b_yb − (I ⊗ B⋆_yb ⊗ I)V]Ω = 0`, for every label. -/
theorem lemma_D_2 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : Fin 4 → Fin 5 → H →L[ℂ] H) (b : Fin 3 → Fin 5 → H →L[ℂ] H)
    (ha : ∀ x α, IsSelfAdjoint (a x α) ∧ a x α * a x α = a x α)
    (hb : ∀ y β, IsSelfAdjoint (b y β) ∧ b y β * b y β = b y β)
    (ha_sum : ∀ x, ∑ α, a x α = 1) (hb_sum : ∀ y, ∑ β, b y β = 1)
    (ha_orth : ∀ x α γ, α ≠ γ → a x α * a x γ = 0)
    (hb_orth : ∀ y β γ, β ≠ γ → b y β * b y γ = 0)
    (hcomm : ∀ x α y β, Commute (a x α) (b y β))
    (Ω : H) (hΩ : ‖Ω‖ = 1) (hzero : inner ℂ Ω (hLoss a b Ω) = 0) :
    (∃ χ : Fin 3 → H, ∀ i j f, jointCol a b i j f Ω = psiStar (i, j) • χ f) ∧
    (∀ x α i j f, jointCol a b i j f (a x α Ω) = ∑ i', Astar x α i i' • jointCol a b i' j f Ω) ∧
    (∀ y β i j f, jointCol a b i j f (b y β Ω) = ∑ j', Bstar y β j j' • jointCol a b i j' f Ω) := by sorry

end SelfTestG5

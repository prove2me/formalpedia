-- Prove2me | Theorems.hex_2e.hex_e9.Thm_BipartiteQS_SchurWeyl_corollary_1_4
-- name    : BipartiteQS.SchurWeyl.corollary_1_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:59:55.881833+00:00
-- url     : https://prove2.me/theorems/2ee9f675-f290-5f77-a8f6-669aa23266f0
-- title:
--   Corollary 1.4 — $V(p_\alpha)$ is the projector onto the isotypic component $V_\alpha^{\oplus m_\alpha}$
-- statement:
--   Let $\rho$ be a representation of the finite group $G$ on a finite-dimensional complex space $V$. Let $p_\alpha$ be a minimal central projection of $\mathcal A(G)$, and $\sigma$ an irreducible representation of the class $\alpha$ associated with it ($\sigma(p_\alpha)\ne0$, Theorem 1.3). Write $V\cong\bigoplus_\beta V_\beta^{\oplus m_\beta}$. Then $\rho(p_\alpha)$ is the projector onto $V_\alpha^{\oplus m_\alpha}$. That is:
--
--   - $\rho(p_\alpha)^2=\rho(p_\alpha)$;
--   - its range is the isotypic component of type $\sigma$, the sum of the images of all intertwining maps $\sigma\to\rho$;
--   - it vanishes on the isotypic component of every irreducible representation $\tau$ not equivalent to $\sigma$.
--
--   Differences from the source:
--   - reading: “V(p_α) is the projector onto V_α^{⊕m_α}” for a decomposition V ≅ ⊕ V_α^{⊕m_α} → ρ(p) idempotent, range = isotypic component of σ, and isotypic components of inequivalent irreducibles lie in its kernel; reason: basis-free form of the decomposition: V is the direct sum of its isotypic components (Theorem 0.7), so these three facts characterise the projector
--   - encoding: representations of G on finite-dimensional complex vector spaces → Representation ℂ G V on V : Type with [FiniteDimensional ℂ V]; reason: Lean convention (universe 0); every finite-dimensional complex representation is isomorphic to one on such a type
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 1.4, p. 5

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

/-- **Corollary 1.4** (Christandl, arXiv:quant-ph/0604183v1, p. 5). Let `ρ` be a representation of
the finite group `G` on a finite-dimensional space `V`, let `p_α` be a minimal central projection
of `A(G)` and let `σ` be an irreducible representation of the class `α` associated with `p_α`
(`σ(p_α) ≠ 0`, Theorem 1.3). If `V ≅ ⊕_β V_β^{⊕ m_β}`, then `ρ(p_α)` is the projector onto
`V_α^{⊕ m_α}`: it is idempotent, its range is the isotypic component of type `α`, and it vanishes
on the isotypic component of every irreducible representation not equivalent to `σ`. -/
theorem corollary_1_4 (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (p : MonoidAlgebra ℂ G) (hp : IsMinimalCentralProjection p)
    (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ G W)
    (hσ : σ.IsIrreducible) (hσp : AssociatedWith σ p) :
    ρ.asAlgebraHom p * ρ.asAlgebraHom p = ρ.asAlgebraHom p ∧
      LinearMap.range (ρ.asAlgebraHom p) = isotypic ρ σ ∧
      ∀ (W' : Type) [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
        (τ : Representation ℂ G W'), τ.IsIrreducible → IsEmpty (Representation.Equiv τ σ) →
          isotypic ρ τ ≤ LinearMap.ker (ρ.asAlgebraHom p) := by sorry

end BipartiteQS.SchurWeyl

-- Prove2me | Theorems.hex_2a.hex_06.Thm_DCPSim_proposition_E_1
-- name    : DCPSim.proposition_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:30.994642+00:00
-- url     : https://prove2.me/theorems/2a06beef-1592-5fb3-86ad-51d7ed539087
-- title:
--   Proposition E.1 — two DCP tableaux represent the same state iff the supports agree and every diagonal quotient is the identity on the support
-- statement:
--   Let $G_a\le D_n$ be DCP-stabilizer groups of states $\psi_a$ and $x_a\in\operatorname{supp}\psi_a$ ($a=1,2$), $V_a=X(G_a)$. If $\psi_2=\lambda\psi_1$ with $|\lambda|=1$ then (E.3) holds: $V_1=V_2$ and $x_1\oplus x_2\in V_1$. If (E.3) holds, then for every basis $v^{(1)},\dots,v^{(r)}$ of $V=V_1$ and all lifts $g_{a,i}\in G_a$ with $\pi(g_{a,i})=v^{(i)}$: $\psi_1,\psi_2$ agree up to global phase iff every $\delta_i=g_{1,i}g_{2,i}^{-1}$ acts as the identity on $|x\rangle$ for every $x$ in the common support $S=x_1\oplus V$.
--
--   Differences from the source:
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
--   - encoding: X(G) = π(G) (Eq. (4.16)) → XG G = F_2-span of π(G), with π read off the normal form (piX); reason: for G ≤ D_n, π is a homomorphism (Proposition D.1), so π(G) is already a subspace and the span equals π(G)
--   - encoding: a state (unit vector); 'up to global phase' → IsUnitVec ψ (Euclidean norm 1); equality up to a factor e^{iθ}, θ ∈ ℝ, or a scalar λ with |λ| = 1; reason: the paper's standing convention (pp. 4-5, 12); same instances
--   - reading: 'every δ_i acts as the identity' for the lifts chosen in (E.4) → for every basis of V and every choice of lifts; reason: (E.4) allows any choice, and the paper notes the criterion does not depend on it
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition E.1, p. 37

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition E.1, p. 37 (tableau-equivalence criterion). Let `G_a ≤ D_n`
be DCP-stabilizer groups of states `ψ_a` and `x_a ∈ supp ψ_a` (`a = 1, 2`), `V_a = X(G_a)`. The
tableaux `(G₁, x₁)` and `(G₂, x₂)` represent the same state up to global phase iff (E.3)
`V₁ = V₂` and `x₁ ⊕ x₂ ∈ V₁` hold and, for a basis `v⁽¹⁾, …, v⁽ʳ⁾` of `V = V₁` and lifts
`g_{a,i} ∈ G_a` with `π(g_{a,i}) = v⁽ⁱ⁾`, every `δᵢ = g_{1,i}g_{2,i}⁻¹` acts as the identity on the
common support `S = x₁ ⊕ V` (for every such choice of basis and lifts). -/
theorem proposition_E_1 {n : ℕ} (G₁ G₂ : Subgroup (Mat n)ˣ) (ψ₁ ψ₂ : Bits n → ℂ)
    (hψ₁ : IsUnitVec ψ₁) (hψ₂ : IsUnitVec ψ₂) (h₁ : IsDCPStabGroup G₁ ψ₁)
    (h₂ : IsDCPStabGroup G₂ ψ₂) (x₁ x₂ : Bits n) (hx₁ : x₁ ∈ supp ψ₁) (hx₂ : x₂ ∈ supp ψ₂) :
    ((∃ l : ℂ, ‖l‖ = 1 ∧ ψ₂ = l • ψ₁) → XG G₁ = XG G₂ ∧ x₁ + x₂ ∈ XG G₁) ∧
    ∀ {r : ℕ} (v : Fin r → Bits n) (g₁ g₂ : Fin r → (Mat n)ˣ),
      XG G₁ = XG G₂ → x₁ + x₂ ∈ XG G₁ → LinearIndependent (ZMod 2) v →
      Submodule.span (ZMod 2) (Set.range v) = XG G₁ →
      (∀ i, g₁ i ∈ G₁ ∧ piX (g₁ i : Mat n) = v i) → (∀ i, g₂ i ∈ G₂ ∧ piX (g₂ i : Mat n) = v i) →
      ((∃ l : ℂ, ‖l‖ = 1 ∧ ψ₂ = l • ψ₁) ↔
        ∀ i, ∀ x, x - x₁ ∈ XG G₁ →
          ((g₁ i * (g₂ i)⁻¹ : (Mat n)ˣ) : Mat n).mulVec (ket x) = ket x) := by sorry

end DCPSim

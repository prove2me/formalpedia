-- Prove2me | Theorems.hex_38.hex_4a.Thm_ShadowIncapacity_proposition_S4
-- name    : ShadowIncapacity.proposition_S4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:09.033387+00:00
-- url     : https://prove2.me/theorems/384a043a-d980-5d9f-8c96-574eed62c00c
-- title:
--   Proposition S4 — complete variance contraction ⇔ second-moment inequality ⇔ complete positivity of the outer defect
-- statement:
--   Let $N:A\to B$ and $M:A\to E$ be quantum channels and $J:L(H_B)\to L(H_E)$ complex-linear and adjoint preserving with $J^\dagger\circ M=N$. The following are equivalent. (i) $J$ is a shadow map witnessing complete observable shadowing of $N$ by $M$. (ii) For every finite reference $R$, every $\tau_{RA}\succeq0$ and every operator $Z_{RB}$, not necessarily Hermitian, $\operatorname{Tr}[Z^\dagger N_R(\tau)Z]\ge\operatorname{Tr}[J_R(Z)^\dagger M_R(\tau)J_R(Z)]$ (S31). (iii) The outer map $\Delta_J:L(H_A)\to L(K_B)$ of Eq. (S29) is completely positive.
--
--   Differences from the source:
--   - encoding: every finite-dimensional reference system R → R = Fin r (ℂ^r) for every r : ℕ, as the first tensor factor; reason: every finite-dimensional Hilbert space is isomorphic to some ℂ^r; same instances
--   - encoding: the traces in (S31) compared as real numbers → their real parts compared; reason: both traces are real (and ≥ 0) for τ ⪰ 0, since N_R(τ), M_R(τ) ⪰ 0; same instances
--   - encoding: Δ_J(τ) ∈ L(K_B), K_B = L(H_B) with the Hilbert–Schmidt inner product → the matrix of Δ_J(τ) on B × B in the basis E_jk ↔ |j⟩|k⟩, with CP for every reference Fin r; reason: the paper's own identification (p. S16); E_jk is an orthonormal basis of K_B
--   - encoding: quantum channels (CPTP maps) → functions on matrices satisfying IsChannel (complex-linear, CP for every reference Fin r, TP); reason: Lean convention; same instances
-- source:
--   arXiv:2607.24693v3, Proposition S4, p. S7, PDF 16

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Proposition S4** (Variance and the CP defect; arXiv:2607.24693v3, p. S7). Let
`N : A → B` and `M : A → E` be quantum channels and let `J : L(H_B) → L(H_E)` be complex-linear,
adjoint preserving, with `J† ∘ M = N`. The following are equivalent:
(i) `J` is a shadow map witnessing complete observable shadowing of `N` by `M`;
(ii) for every finite reference `R`, every `τ_{RA} ⪰ 0` and every operator `Z_{RB}` (not necessarily
Hermitian), `Tr[Z† N_R(τ) Z] ≥ Tr[J_R(Z)† M_R(τ) J_R(Z)]` (S31);
(iii) the outer map `Δ_J` of Eq. (S29) is completely positive. -/
theorem proposition_S4 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (N : SOp A B) (M : SOp A E) (hN : IsChannel N) (hM : IsChannel M) (J : SOp B E)
    (hJlin : IsCLinear J) (hJadj : IsAdjPres J) (hJ : ∀ X : Op A, hsAdj J (M X) = N X) :
    List.TFAE
      [IsShadowMap M N J,
       ∀ (r : ℕ) (τ : Op (Fin r × A)) (Z : Op (Fin r × B)), τ.PosSemidef →
         ((ampR J Z)ᴴ * ampR M τ * ampR J Z).trace.re ≤ (Zᴴ * ampR N τ * Z).trace.re,
       IsCP (outerDefect N M J)] := by sorry

end ShadowIncapacity

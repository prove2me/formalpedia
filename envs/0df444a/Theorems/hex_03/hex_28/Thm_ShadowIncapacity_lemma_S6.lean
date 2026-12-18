-- Prove2me | Theorems.hex_03.hex_28.Thm_ShadowIncapacity_lemma_S6
-- name    : ShadowIncapacity.lemma_S6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:00.574046+00:00
-- url     : https://prove2.me/theorems/03288651-e599-511f-b4de-5dfd7b7c9ce9
-- title:
--   Lemma S6 — left-weight domination implies BKM domination
-- statement:
--   Let $\sigma_B\succ0$ and $\omega_E\succ0$ be faithful states and $J:K_B\to K_E$ complex-linear and adjoint preserving. If $J^\dagger\circ L_\omega\circ J\preceq L_\sigma$ (S40), i.e. $\langle J(Y),\omega J(Y)\rangle_{HS}\le\langle Y,\sigma Y\rangle_{HS}$ for every $Y\in K_B$, then $g_\omega(Z)\ge g_\sigma(J^\dagger(Z))$ for every Hermitian $Z_E\in K_E$ (S41).
--
--   Differences from the source:
--   - encoding: the Löwner order J† ∘ L_ω ∘ J ⪯ L_σ of superoperators on K_B → Re Tr((J Y)† ω J Y) ≤ Re Tr(Y† σ Y) for every Y; reason: both sides are self-adjoint superoperators, so the order is the inequality of their (real) quadratic forms ⟨Y, ·Y⟩; same instances
--   - encoding: g_σ(X) as the resolvent integral (S19) → the closed form Σ_{ij} X̃_ij X̃_ji (ln λ_i − ln λ_j)/(λ_i − λ_j) in an eigenbasis of σ (Eqs. (S44)–(S45)); reason: ∫_0^∞ ds/((λ_i+s)(λ_j+s)) = (ln λ_i − ln λ_j)/(λ_i − λ_j); same value at every faithful σ, the only σ used
-- source:
--   arXiv:2607.24693v3, Lemma S6, p. S9, PDF 18

import Mathlib
import Definitions.hex_01.hex_53.Def_ShadowIncapacity_Orders

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open BenyOreshkov.AQEC (stinespringMap stinespringComp)

/-- **Lemma S6** (From left-weight domination to BKM domination; arXiv:2607.24693v3, p. S9).
Let `σ_B ≻ 0` and `ω_E ≻ 0` be faithful states and let `J : K_B → K_E` be complex-linear and adjoint
preserving. If `J† ∘ L_ω ∘ J ⪯ L_σ` (S40) in the Löwner order of the Hilbert–Schmidt inner product,
i.e. `⟨J(Y), ω J(Y)⟩ ≤ ⟨Y, σ Y⟩` for every `Y ∈ K_B`, then `g_ω(Z) ≥ g_σ(J†(Z))` for every Hermitian
`Z_E ∈ K_E` (S41). -/
theorem lemma_S6 {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    (σ : Op B) (ω : Op E) (hσ : IsFaithfulState σ) (hω : IsFaithfulState ω) (J : SOp B E)
    (hJlin : IsCLinear J) (hJadj : IsAdjPres J)
    (hdom : ∀ Y : Op B, ((J Y)ᴴ * ω * J Y).trace.re ≤ (Yᴴ * σ * Y).trace.re) :
    ∀ Z : Op E, Z.IsHermitian → bkm σ (hsAdj J Z) ≤ bkm ω Z := by sorry

end ShadowIncapacity

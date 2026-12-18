-- Prove2me | Theorems.hex_01.hex_19.Thm_RightEntanglement_theorem_6
-- name    : RightEntanglement.theorem_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:00.886333+00:00
-- url     : https://prove2.me/theorems/01194923-15dd-5a8b-9690-4925a5377906
-- title:
--   Theorem 6 — perfect strategies using $|\psi_D\rangle$ ⟺ $q$-message zero-error codes for $N_G$ using $|\chi_D\rangle$
-- statement:
--   Let $G$ be a game with nonempty finite question sets $X$, $Y$, nonempty finite answer sets and a full-support distribution, and $q=|X|+|Y|$. Let $D=\operatorname{diag}(\lambda_1,\dots,\lambda_d)>0$ satisfy $\operatorname{Tr}(D^2)=1$, and
--   $$|\psi_D\rangle=\sum_{r=1}^d\lambda_r|r,r\rangle,\qquad|\chi_D\rangle=\frac1{\sqrt{\operatorname{Tr}D}}\sum_{r=1}^d\sqrt{\lambda_r}|r,r\rangle.\qquad(29)$$
--   Then $G$ has a perfect strategy using $|\psi_D\rangle$ (local spaces $\mathbb C^d$, arbitrary POVMs, winning probability $1$) if and only if $N_G$ admits a $q$-message one-shot zero-error code using $|\chi_D\rangle$. Both directions preserve Schmidt rank and maximal entanglement: $|\psi_D\rangle$ and $|\chi_D\rangle$ have the same Schmidt rank, and one is maximally entangled iff the other is.
--
--   Differences from the source:
--   - reading: zero-error codes and α* ("the largest feasible M" in the operator characterization (8) of [CLMW10]) → codes are the operator conditions (8) (`IsCode`); α* and α*_ME are the suprema over ℕ of the feasible M, with ρ = I_n/n for α*_ME; reason: the paper defines α* through (8) (p. 8) and does not prove the [CLMW10] equivalence; the feasible sets are nonempty and bounded, so the suprema are maxima
--   - encoding: codes for the channel N_G → codes (8) on its confusability graph `gameGraph G` = Γ_G; reason: N_G is specified only through its confusability graph (Section 4.1), and codes (8) depend only on the graph
--   - encoding: a code using |χ_D⟩ → a code (8) whose ρ is Bob's reduced state of χ_D, i.e. ρ = D / Tr D; reason: the realization of Section 2.3 turns (8) with this ρ into a code with shared state χ_D, and Bob's reduced state of a code's shared state is its ρ
--   - encoding: "both directions preserve Schmidt rank and maximal entanglement" → a separate conjunct about the two states: equal Schmidt ranks, and IsMaxEntangled ψ_D ↔ IsMaxEntangled χ_D; reason: the correspondence is between strategies using ψ_D and codes using χ_D, so preservation is the relation between these two states
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Theorem 6, p. 14

import Definitions.hex_cd.hex_74.Def_RightEntanglement_ZeroError

namespace RightEntanglement

/-- Theorem 6 (perfect-strategy correspondence), arXiv:2610.06512v1, p. 14. Let `G` be a game
(nonempty finite question sets, nonempty answer sets, full-support distribution), and let
`D = diag(λ_1, …, λ_d) > 0` with `Tr(D²) = 1`; put `|ψ_D⟩ = ∑_r λ_r |r, r⟩` and
`|χ_D⟩ = (Tr D)^{-1/2} ∑_r √λ_r |r, r⟩` (29). Then `G` has a perfect strategy using `|ψ_D⟩` iff
`N_G` admits a `q`-message one-shot zero-error code using `|χ_D⟩`, `q = |X| + |Y|`. Both directions
preserve Schmidt rank and maximal entanglement: `ψ_D` and `χ_D` have the same Schmidt rank, and one
is maximally entangled iff the other is. -/
theorem theorem_6 {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) (hG : G.Valid) (d : ℕ) (lam : Fin d → ℝ)
    (hlam : ∀ r, 0 < lam r) (hnorm : ∑ r, lam r ^ 2 = 1) :
    ((∃ (E : X → A → Matrix (Fin d) (Fin d) ℂ) (F : Y → B → Matrix (Fin d) (Fin d) ℂ),
        (∀ x, IsPOVM (E x)) ∧ (∀ y, IsPOVM (F y)) ∧ winProbOf G (psiD lam) E F = 1) ↔
      CodeUsing (gameGraph G) (Fintype.card X + Fintype.card Y) (chiD lam)) ∧
    schmidtRank (psiD lam) = schmidtRank (chiD lam) ∧
    (IsMaxEntangled (psiD lam) ↔ IsMaxEntangled (chiD lam)) := by sorry

end RightEntanglement

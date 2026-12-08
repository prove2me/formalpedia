-- Prove2me | Theorems.hex_40.hex_fb.Thm_MadhokDiscord_markup_nonneg
-- name    : MadhokDiscord.markup_nonneg
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:47.853134+00:00
-- url     : https://prove2.me/theorems/40fb0a4c-58fa-5f41-ad16-f8ca28953771
-- title:
--   Mark-up inequality — $S(A'|B')=\sum_jp_jS(\rho_{A|j})\ge S(A|B)$ for every POVM on $B$
-- statement:
--   For every density matrix $\rho_{AB}$ and every POVM $\{\Pi_j\}$ on $B$ (any finite number of outcomes, not only rank one), the merging cost of the post-measurement state is $S(A'|B')_{\rho'}=\sum_jp_jS(\rho_{A|j})$, and $\sum_jp_jS(\rho_{A|j})\ge S(A|B)_\rho$: there is always a mark-up in the cost of state merging.
--
--   Differences from the source:
--   - reading: ρ′_AB = Σ_j p_j ρ_{A|j} ⊗ π_j with {π_j} 'orthogonal projectors resulting from a Neumark extension' → postMeas ρ M = Σ_j Tr_B((I_A ⊗ M_j)ρ) ⊗ |j⟩⟨j| on A × Fin n (rank-one register projectors |j⟩⟨j|, no division by p_j); reason: with higher-rank π_j the state is not normalized and S(B′) = H(p) in Eq. (9) fails; p_j ρ_{A|j} = Tr_B((I⊗M_j)ρ) also for p_j = 0
-- source:
--   Madhok, Datta, Interpreting quantum discord through quantum state merging, arXiv:1008.4135v2, Mark-up inequality, p. 3

import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

namespace MadhokDiscord

/-- **Mark-up inequality** (Madhok, Datta, arXiv:1008.4135v2, p. 3): for every POVM `{Π_j}` on
`B`, the post-measurement merging cost is `S(A′|B′) = Σ_j p_j S(ρ_{A|j})`, and
`Σ_j p_j S(ρ_{A|j}) ≥ S(A|B)`: there is always a mark-up in the cost of state merging. -/
theorem markup_nonneg {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    {n : ℕ} (M : Fin n → Matrix B B ℂ) (hM : QAlgorithms.IsPOVM M) :
    condEntropy (postMeas ρ M) = DattaDiscord.measuredCondEntropy ρ M ∧
    condEntropy ρ ≤ DattaDiscord.measuredCondEntropy ρ M := by sorry

end MadhokDiscord

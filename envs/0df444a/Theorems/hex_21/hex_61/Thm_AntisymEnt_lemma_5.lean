-- Prove2me | Theorems.hex_21.hex_61.Thm_AntisymEnt_lemma_5
-- name    : AntisymEnt.lemma_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:39.319214+00:00
-- url     : https://prove2.me/theorems/2161e8c1-7c97-53e8-beea-f7f5b4ada829
-- title:
--   Lemma 5 — the distillable key is at most the squashed entanglement, $K_D(\rho)\le E_{sq}(\rho)$
-- statement:
--   For every bipartite state $\rho_{AB}$ on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$,
--   $$K_D(\rho_{AB})\le E_{sq}(\rho_{AB}),$$
--   where $K_D$ is the distillable key of Eq. (3) and $E_{sq}(\rho)=\inf\{\tfrac12I(A;B|E)_\omega:\operatorname{Tr}_E\omega_{ABE}=\rho\}$ is the squashed entanglement of Eq. (4) (entropies in bits).
--
--   Differences from the source:
--   - reading: lim_{n→∞} in Eq. (3) → limsup_{n→∞} (K_D⁺); reason: the paper does not show that the limit exists; limsup is the larger value, so an upper bound on K_D⁺ is the strongest form of an upper bound on K_D
--   - encoding: lim_{ε→0} in Eq. (3) → infimum over ε > 0; reason: the inner quantity is non-decreasing in ε, so the limit is this infimum
--   - reading: LOCC maps implemented by "a multi-round protocol" of local operations and classical communication (p. 1) → finite-round LOCC: compositions of one-way rounds (a local instrument for one party in Kraus form, its outcome sent, a channel for the other party depending on it) through arbitrary finite intermediate systems; reason: the paper does not fix the number of rounds; every protocol it uses has finitely many rounds, and with the ε-slack of (2)-(3) the finite-round class gives the same rates as its closure
--   - reading: "all bipartite quantum states" → states on ℂ^{d_A} ⊗ ℂ^{d_B} with any finite local dimensions, and finite-dimensional extensions E in E_sq; reason: the paper's standing setting is finite-dimensional (p. 1, and d is "the dimension of the system" throughout)
--   - encoding: real-valued measures, possibly +∞ → values in [0, ∞] (ℝ≥0∞); real bounds enter through ENNReal.ofReal; reason: every real bound compared is nonnegative, so ofReal changes no value
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Lemma 5, p. 6

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_24.hex_97.Def_AntisymEnt_LOCC
import Definitions.hex_2c.hex_86.Def_AntisymEnt_Operational
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Lemma 5** (arXiv:0910.4151v5, p. 6). For every finite-dimensional bipartite state `ρ_AB`,
the distillable key is at most the squashed entanglement: `K_D(ρ_AB) ≤ E_sq(ρ_AB)`. `K_D` is the
`limsup` form `K_D⁺` of Eq. (3) with arbitrary finite shields; `E_sq` is Eq. (4) with finite
extensions, entropies in bits. -/
theorem lemma_5 {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (hρ : IsState ρ) :
    distKey ρ ≤ squashedEnt ρ := by sorry

end AntisymEnt

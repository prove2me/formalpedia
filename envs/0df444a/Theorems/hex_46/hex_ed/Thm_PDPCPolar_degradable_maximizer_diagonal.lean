-- Prove2me | Theorems.hex_46.hex_ed.Thm_PDPCPolar_degradable_maximizer_diagonal
-- name    : PDPCPolar.degradable_maximizer_diagonal
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:18:11.749681+00:00
-- url     : https://prove2.me/theorems/46ed15d7-9701-54c5-9b2a-a81473325c70
-- title:
--   Degradable PDPC channels: some maximizer of $-H(A|B)_\sigma$ is $|\chi\rangle=\sum_x\sqrt{p_x}|x\rangle|x\rangle$
-- statement:
--   Let $N$ be a degradable PDPC channel (some quantum channel $D$ satisfies $D\circ N=N^c$). Then there is a probability vector $p$ such that $|\chi_p\rangle_{AB}=\sum_{x\in\mathbb F_d}\sqrt{p_x}|x\rangle_A|x\rangle_B$ maximizes the coherent information: $-H(A|B)_{\sigma}\le-H(A|B)_{\sigma_p}$ for every pure input $|\chi\rangle_{AB}$ with $A\cong\mathbb C^d$, where $\sigma=N_B[\chi_{AB}]$ and $\sigma_p=N_B[\chi_{p,AB}]$.
--
--   Differences from the source:
--   - reading: "the input state |χ⟩ which maximizes −H(A|B)_σ is of the form Σ_x √p_x |x⟩|x⟩" → there exists p such that χ_p is a maximizer; reason: the argument (phase covariance and concavity) gives a maximizer of this form; uniqueness is not claimed and need not hold
--   - encoding: input states |χ⟩_AB with any reference A → pure inputs with A ≅ ℂ^d; reason: −H(A|B)_σ depends only on the input state Tr_A χ, which always has a purification with A ≅ ℂ^d; same set of values
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Degradable PDPC maximizer (Sec. 2.4, p. 5), p. 5

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC

open Matrix
open scoped ComplexOrder

namespace PDPCPolar

/-- arXiv:2610.03674v1, Sec. 2.4, p. 5.
For a degradable PDPC channel `N`, some input state `|χ⟩_AB` maximizing `−H(A|B)_σ`,
`σ_AB = N_B[χ_AB]`, is of the form `|χ⟩_AB = ∑_{x ∈ F_d} √p_x |x⟩_A|x⟩_B`: there is a probability
vector `p` such that `χ_p` attains the maximum of the coherent information over all pure inputs
`|χ⟩_AB` (`A = ℂ^d`). -/
theorem degradable_maximizer_diagonal (d : ℕ) [Fact d.Prime] (α : ZMod d → ZMod d → ℂ)
    (hα : IsPDPC α) (hdeg : IsDegradable α) :
    ∃ p : ZMod d → ℝ, IsProbVec p ∧
      ∀ χ : ZMod d × ZMod d → ℂ, IsUnitVec χ → cohInfo α χ ≤ cohInfo α (chiP p) := by sorry

end PDPCPolar

-- Prove2me | Theorems.hex_27.hex_fd.Thm_BrandaoWitnessEnt_proposition_1
-- name    : BrandaoWitnessEnt.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:50:24.85974+00:00
-- url     : https://prove2.me/theorems/27fd0627-613c-5a56-bd85-bb30264d2f88
-- title:
--   Proposition 1 — $E_{n:m}$ is an entanglement monotone for every $n,m\ge0$
-- statement:
--   Let $\rho$ be a density operator on a $k$-partite space $\mathbb C^{d_1}\otimes\cdots\otimes\mathbb C^{d_k}$, $r$ a separability level, and $n,m\ge0$ real. Let $E_{n:m}$ be the witnessed entanglement $\max\{0,-\inf\operatorname{Re}\operatorname{Tr}(W\rho)\}$ over the $r$-witnesses $W$ (Eq. (3)) with $-nI\preceq W\preceq mI$. Consider a separable instrument: outcomes $i$, each with product Kraus operators $A_{ij}=A^1_{ij}\otimes\cdots\otimes A^k_{ij}$ ($A^l_{ij}:\mathbb C^{d_l}\to\mathbb C^{d'_l}$) such that $\sum_{i,j}A_{ij}^\dagger A_{ij}\preceq I$. Outcome $i$ has probability $p_i=\operatorname{Tr}\sum_jA_{ij}\rho A_{ij}^\dagger$ and conditional state $\rho'_i=\sum_jA_{ij}\rho A_{ij}^\dagger/p_i$. Then
--   $$\sum_ip_i\,E_{n:m}(\rho'_i)\le E_{n:m}(\rho).$$
--
--   Differences from the source:
--   - generalization: a LOCC protocol, with final states ρ′_i = A_iρA_i†/p_i (one product Kraus operator per outcome, Eq. (19)) → any separable instrument: finitely many outcomes, finitely many product Kraus operators A_ij = ⊗_l A^l_ij per outcome, any output dimensions d′, Σ A†A ⪯ I; reason: every LOCC protocol is a separable instrument, and the paper's proof itself works with product Kraus operators; the bound for all separable instruments contains the LOCC statement
--   - generalization: separability with respect to the fully separable states (r = 1) → every separability level r of Eq. (3) (witnesses positive on r-separable states); reason: r = 1 is the paper's statement; the paper defines the levels in Sec. II and uses them in Sec. IV (E^m)
--   - encoding: min over W ∈ M → sInf of {Re Tr(Wρ) | W ∈ M}; reason: the value set is bounded below for these sets, so the infimum is the paper's minimum; Lean's sInf ∅ = 0 gives E = 0, as max{0, −min ∅} does
--   - encoding: ρ′_i defined for outcomes that occur → condState is the zero matrix when p_i = 0, and the sum runs over all outcomes; reason: an outcome with p_i = 0 has weight p_i = 0, so the sum is the paper's
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Proposition 1, p. 4

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Proposition 1** (p. 4, Eq. (18)). For every `n, m ≥ 0` and every separability level `r`,
`E_{n:m}` is an entanglement monotone on a `k`-partite split: for every density operator `ρ` and
every separable instrument (outcomes `i`, product Kraus operators `A_{ij} = ⊗_l A^l_{ij}`,
`Σ_{i,j} A_{ij}†A_{ij} ⪯ I`, output dimensions `d'`), with outcome probabilities `p_i` and
conditional states `ρ'_i`, `Σ_i p_i E_{n:m}(ρ'_i) ≤ E_{n:m}(ρ)`. Every LOCC protocol is such an
instrument. -/
theorem proposition_1 {k : ℕ} (d d' : Fin k → ℕ) (r : ℕ) (n m : ℝ) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (ρ : Op d) (hρ : IsDensity ρ) {N K : ℕ}
    (A : Fin N → Fin K → (l : Fin k) → Matrix (Fin (d' l)) (Fin (d l)) ℂ)
    (hA : IsSepInstrument A) :
    ∑ i, outcomeProb A ρ i * Enm r n m (condState A ρ i) ≤ Enm r n m ρ := by sorry

end BrandaoWitnessEnt

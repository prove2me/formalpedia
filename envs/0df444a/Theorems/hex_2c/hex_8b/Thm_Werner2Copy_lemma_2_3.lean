-- Prove2me | Theorems.hex_2c.hex_8b.Thm_Werner2Copy_lemma_2_3
-- name    : Werner2Copy.lemma_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:12:18.88314+00:00
-- url     : https://prove2.me/theorems/2c8bbeee-9524-57e6-ac2a-6a660870fbfa
-- title:
--   Lemma 2.3 — $\|(\Pi_A^{(13)}\otimes\Pi_A^{(24)})\psi\|^2\le\tfrac12\|\psi\|^2$ on $H(12)\vee H(34)$ when $\dim H\le2$
-- statement:
--   Let $H\subseteq\mathbb C^d\otimes\mathbb C^d$ be a subspace with $\dim H\le2$. Then for every symmetric vector $\psi\in H(12)\vee H(34)\subseteq(\mathbb C^d)^{\otimes4}$, that is $\psi\in\mathrm{span}\{x\otimes y:x,y\in H\}$ with $F^{(13)}F^{(24)}\psi=\psi$,
--
--   $$
--   \|(\Pi_A^{(13)}\otimes\Pi_A^{(24)})\psi\|^2\le\tfrac12\|\psi\|^2 .\tag{4}
--   $$
--
--   No normalisation of $\psi$ and no lower bound on $d$ are assumed (the paper states neither).
--
--   Differences from the source:
--   - encoding: $\psi\in H(12)\vee H(34)$, $\dim H\le2$ → `ψ ∈ tensorSpan H`, `flip13 (flip24 ψ) = ψ`, `Module.finrank ℂ H ≤ 2`; reason: the paper defines $H(12)\vee H(34)$ as the $F^{(13)}F^{(24)}$-symmetric subspace of $H(12)\otimes H(34)$ (p. 4); norms are recorded squared
-- source:
--   Fu, Gao, Park, A solution to 2-copy distillability of Werner states, arXiv:2607.21367v3, Lemma 2.3, p. 5

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_f3.hex_ed.Def_Werner2Copy_FourFactor

open Matrix
open scoped ComplexOrder

namespace Werner2Copy

/-- **Lemma 2.3**, arXiv:2607.21367v3, p. 5. Let `H ⊆ C^d ⊗ C^d` be a subspace with `dim H ≤ 2`.
For every symmetric vector `ψ ∈ H(12) ∨ H(34) ⊆ (C^d)^{⊗4}` — that is, `ψ ∈ span{x ⊗ y : x, y ∈ H}`
and `F^(13) F^(24) ψ = ψ` — one has `‖(Π_A^(13) ⊗ Π_A^(24)) ψ‖² ≤ ½ ‖ψ‖²` (Eq. (4)).
No normalisation of `ψ` and no lower bound on `d`. -/
theorem lemma_2_3 (d : ℕ) (H : Submodule ℂ (Fin d × Fin d → ℂ)) (hH : Module.finrank ℂ H ≤ 2)
    (ψ : V4 d) (hψH : ψ ∈ tensorSpan H) (hψs : flip13 (flip24 ψ) = ψ) :
    WernerTwoCopy.vecNormSq (Qproj ψ) ≤ (1 / 2) * WernerTwoCopy.vecNormSq ψ := by sorry

end Werner2Copy

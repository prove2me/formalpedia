-- Prove2me | Theorems.hex_13.hex_b3.Thm_DCPFourierNoGo_lemma_3_3
-- name    : DCPFourierNoGo.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:21.875255+00:00
-- url     : https://prove2.me/theorems/13b3369b-2674-5c65-86d3-0e17687f2aa4
-- title:
--   Lemma 3.3 — trace norm of an average
-- statement:
--   Let $X$ be a finite nonempty set, $(p_x)_{x\in X}$ a probability distribution ($p_x\ge0$, $\sum_xp_x=1$), and $(A_x)_{x\in X}$ operators on the same finite-dimensional space. Then
--
--   $$
--   \Big\|\sum_{x\in X}p_xA_x\Big\|_1\le\sum_{x\in X}p_x\|A_x\|_1\le\max_{x\in X}\|A_x\|_1 .
--   $$
--
--   In particular, for any two families of quantum states $(\rho_x)_{x\in X}$ and $(\sigma_x)_{x\in X}$,
--
--   $$
--   \tfrac12\Big\|\sum_{x}p_x\rho_x-\sum_xp_x\sigma_x\Big\|_1\le\max_{x\in X}\tfrac12\|\rho_x-\sigma_x\|_1 .
--   $$
--
--   The lemma lets the proofs of Claims 4.1 and 4.5 bound an averaged state by its worst conditional term.
--
--   Differences from the source:
--   - encoding: finite-dimensional operators on the same space → square complex matrices indexed by one finite type; the three conclusions as a conjunction, max as Finset.sup' over the nonempty finite X; reason: operators on a finite-dimensional space are matrices in a basis; same instances
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Lemma 3.3, p. 7

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

namespace DCPFourierNoGo

/-- **Lemma 3.3** (norm of an average; arXiv:2609.40062v1, p. 7). Let `X` be a finite nonempty
set, `(p_x)_{x ∈ X}` a probability distribution and `(A_x)_{x ∈ X}` operators on the same
finite-dimensional space. Then
`‖Σ_x p_x A_x‖₁ ≤ Σ_x p_x ‖A_x‖₁ ≤ max_x ‖A_x‖₁`,
and, in particular, for any two families of quantum states `(ρ_x)`, `(σ_x)`,
`½‖Σ_x p_x ρ_x − Σ_x p_x σ_x‖₁ ≤ max_x ½‖ρ_x − σ_x‖₁`. -/
theorem lemma_3_3 {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (A : X → Matrix ι ι ℂ) :
    WildeQIT.traceNorm (∑ x, (p x : ℂ) • A x) ≤ ∑ x, p x * WildeQIT.traceNorm (A x) ∧
    ∑ x, p x * WildeQIT.traceNorm (A x) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun x => WildeQIT.traceNorm (A x)) ∧
    ∀ ρ σ : X → Matrix ι ι ℂ, (∀ x, WildeQIT.IsDensityOperator (ρ x)) →
      (∀ x, WildeQIT.IsDensityOperator (σ x)) →
      (1 / 2 : ℝ) * WildeQIT.traceNorm (∑ x, (p x : ℂ) • ρ x - ∑ x, (p x : ℂ) • σ x) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun x => (1 / 2 : ℝ) * WildeQIT.traceNorm (ρ x - σ x)) := by sorry

end DCPFourierNoGo

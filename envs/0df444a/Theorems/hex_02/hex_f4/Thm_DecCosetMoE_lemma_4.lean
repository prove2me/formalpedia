-- Prove2me | Theorems.hex_02.hex_f4.Thm_DecCosetMoE_lemma_4
-- name    : DecCosetMoE.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:41.5945+00:00
-- url     : https://prove2.me/theorems/02f4a6a9-f851-57bf-9124-944277ad2836
-- title:
--   Lemma 4 (Spectral perturbation)
-- statement:
--   Let $A,B$ be Hermitian operators on the same finite-dimensional Hilbert space, $\kappa>\ell$, $\Pi=1[A\ge\kappa]$ and $Q=1[B\le\ell]$. Then $\|Q\Pi\|\le\|A-B\|/(\kappa-\ell)$, and the same bound holds for $Q\otimes I$ and $\Pi\otimes I$ on an arbitrary additional finite-dimensional register.
--
--   Differences from the source: none.
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Lemma 4, p. 36

import Mathlib
import Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

/-- **Lemma 4 (Spectral perturbation)** (arXiv:2608.18841v2, Lemma 4, p. 36). Let `A, B` be
Hermitian operators on the same finite-dimensional Hilbert space, `κ > ℓ`, `Π := 1[A ≥ κ]` and
`Q := 1[B ≤ ℓ]` (orthogonal projectors onto the spans of the eigenvectors with eigenvalues
`≥ κ`, resp. `≤ ℓ`). Then `‖QΠ‖ ≤ ‖A − B‖/(κ − ℓ)`, and the same bound holds after tensoring `Π`
and `Q` with the identity on an arbitrary additional (finite-dimensional) register. -/
theorem lemma_4 {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (κ l : ℝ) (hκl : l < κ) :
    opNormInf (projLE B l * projGE A κ) ≤ opNormInf (A - B) / (κ - l) ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R],
        opNormInf ((projLE B l ⊗ₖ (1 : Matrix R R ℂ)) * (projGE A κ ⊗ₖ (1 : Matrix R R ℂ))) ≤
          opNormInf (A - B) / (κ - l) := by sorry

end DecCosetMoE

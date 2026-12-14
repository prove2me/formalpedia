-- Prove2me | Theorems.hex_43.hex_a1.Thm_BeyondKappaQLS_corollary_9
-- name    : BeyondKappaQLS.corollary_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:05.064004+00:00
-- url     : https://prove2.me/theorems/43a187bd-39eb-5f51-8db3-062b71cc4114
-- title:
--   Corollary 9 (block encoding of the augmented matrix and the constrained orthogonal decomposition of $G_0[0;1]$)
-- statement:
--   Let $A$ be invertible with $\|A\|\le1$, block encoded by $O_A$, $|b\rangle$ a normalized state prepared by $O_b$, $x=A^{-1}|b\rangle$, and $\beta>0$. With $G_0,G_1$ of (100), $\Pi_0=G_0G_0^\dagger$, $\Pi_1=G_1G_1^\dagger$:
--   - $G_0$ and $G_1$ are isometries ($G_0^\dagger G_0=I$, $G_1^\dagger G_1=I$), and $G_1^\dagger G_0=\frac1{\sqrt{\beta^2+1}}[\beta A\ \ -|b\rangle]$;
--   - $G_1^\dagger$ uses one controlled query to $O_A$ and $O_b$: $G_1^\dagger=F^\dagger\,(O_A\oplus(I\otimes O_b))$ for a fixed isometry $F$ that does not depend on the oracles;
--   - (101) $G_0\begin{bmatrix}0\\1\end{bmatrix}=\frac{\beta}{\sqrt{\|x\|^2+\beta^2}}\frac{1}{\sqrt{\|x\|^2+\beta^2}}G_0\begin{bmatrix}x\\\beta\end{bmatrix}-\frac{\|x\|}{\sqrt{\|x\|^2+\beta^2}}\frac{\beta}{\|x\|\sqrt{\|x\|^2+\beta^2}}G_0\begin{bmatrix}x\\-\|x\|^2/\beta\end{bmatrix}$
--   $=\frac{\beta}{\sqrt{\|x\|^2+\beta^2}}\frac{1}{\sqrt{\|x\|^2+\beta^2}}G_0\begin{bmatrix}x\\\beta\end{bmatrix}-\frac{\|x\|}{\sqrt{\|x\|^2+\beta^2}}\Pi_0\Pi_1\frac{\sqrt{\beta^2+1}}{\|x\|\sqrt{\|x\|^2+\beta^2}}G_1A^{-1\dagger}x$;
--   - the first term lies in $\mathrm{Im}(\Pi_0)\cap\mathrm{Ker}(\Pi_1)$ ($\Pi_0G_0[x;\beta]=G_0[x;\beta]$, $\Pi_1G_0[x;\beta]=0$), the second lies in $\mathrm{Im}(\Pi_0\Pi_1)$, and the two are orthogonal: $(101)\in(\mathrm{Im}(\Pi_0)\cap\mathrm{Ker}(\Pi_1))\oplus\mathrm{Im}(\Pi_0\Pi_1)$.
--
--   Differences from the source:
--   - reading: using 1 controlled query to O_A and O_b → ∃ isometry F (depending only on β, N, n_A) with G₁† = F†·fromBlocks(O_A, 0, 0, I ⊗ O_b) for all oracles; reason: the block-diagonal operator is one application of O_A and of O_b controlled by the direct-sum flag (Eq. (91))
--   - encoding: ∈ (Im(Π₀) ∩ Ker(Π₁)) ⊕ Im(Π₀Π₁) → Π₀G₀[x;β] = G₀[x;β], Π₁G₀[x;β] = 0, the second term written as Π₀Π₁(·), and ⟨G₀[x;β], Π₀Π₁G₁A^{-1†}x⟩ = 0; reason: the same memberships; scalar multiples stay in the subspaces
--   - encoding: direct sums ℂ^N ⊕ ℂ and (ℂ^{n_A}⊗ℂ^N) ⊕ (ℂ^{n_A}⊗ℂ^N), column vectors [y;a] → Sum index types Fin N ⊕ Unit and (Fin nA × Fin N) ⊕ (Fin nA × Fin N); augVec y a; reason: the same spaces
--   - reading: A block encoded by O_A (Eq. (20), A = G_1† O_A G_0) → standard form A = (⟨0|⊗I) O_A (|0⟩⊗I), O_A unitary on ℂ^{nA} ⊗ ℂ^N for every ancilla size nA ≥ 1; reason: the paper's first simplified form (p. 12), used by its solvers (Eq. (100)); any block encoding with query-free isometries G_0, G_1 becomes one of this form at the same query cost
--   - encoding: an invertible square matrix A, vectors |b⟩, x → A : Matrix (Fin N) (Fin N) ℂ, vectors Fin N → ℂ, every N; reason: the paper's finite-dimensional setting; same objects
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Corollary 9, p. 31

import Mathlib
import Definitions.hex_9f.hex_32.Def_BeyondKappaQLS_Query
import Definitions.hex_d6.hex_18.Def_BeyondKappaQLS_Augmented

set_option autoImplicit false

open Matrix
open scoped Kronecker

namespace BeyondKappaQLS

/-- **Corollary 9** (arXiv:2607.07691v2, p. 31). Let `A` be invertible with `‖A‖ ≤ 1`, block
encoded by `O_A`, `|b⟩` a normalized state prepared by `O_b`, `x = A⁻¹|b⟩`, and `β > 0`. Then
`G₀`, `G₁` of (100) are isometries with `G₁†G₀ = (1/√(β²+1)) [βA, −|b⟩]`, and `G₁†` uses one
controlled query to `O_A` and `O_b`: `G₁† = F† (O_A ⊕ (I ⊗ O_b))` for a fixed isometry `F`
independent of the oracles. Moreover, with `Π₀ = G₀G₀†`, `Π₁ = G₁G₁†`, (101):
`G₀[0;1] = (β/√(‖x‖²+β²))(1/√(‖x‖²+β²)) G₀[x;β]
  − (‖x‖/√(‖x‖²+β²))(β/(‖x‖√(‖x‖²+β²))) G₀[x; −‖x‖²/β]
 = (β/√(‖x‖²+β²))(1/√(‖x‖²+β²)) G₀[x;β]
  − (‖x‖/√(‖x‖²+β²)) Π₀Π₁ (√(β²+1)/(‖x‖√(‖x‖²+β²))) G₁A^{-1†}x`,
where the first term lies in `Im(Π₀) ∩ Ker(Π₁)`, the second in `Im(Π₀Π₁)`, and the two are
orthogonal. -/
theorem corollary_9 {N nA : ℕ} [NeZero N] [NeZero nA] (A : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin N → ℂ) (OA : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ)
    (Ob : Matrix (Fin N) (Fin N) ℂ) (hinst : IsQLSInstance A b OA Ob) (β : ℝ) (hβ : 0 < β) :
    -- isometries and the block encoding of the augmented matrix
    (augG0 N nA)ᴴ * augG0 N nA = 1 ∧ (augG1 β OA Ob)ᴴ * augG1 β OA Ob = 1 ∧
    augG1adj β OA Ob * augG0 N nA = augMatrix β A b ∧
    -- one controlled query to `O_A` and `O_b`
    (∃ F : Matrix ((Fin nA × Fin N) ⊕ (Fin nA × Fin N)) (Fin N) ℂ, Fᴴ * F = 1 ∧
      ∀ (OA' : Matrix (Fin nA × Fin N) (Fin nA × Fin N) ℂ) (Ob' : Matrix (Fin N) (Fin N) ℂ),
        augG1adj β OA' Ob' = Fᴴ * Matrix.fromBlocks OA' 0 0 ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Ob')) ∧
    -- (101), first line
    augG0 N nA *ᵥ augVec 0 1 =
      (((β / Real.sqrt (vnorm (solution A b) ^ 2 + β ^ 2)) *
          (1 / Real.sqrt (vnorm (solution A b) ^ 2 + β ^ 2)) : ℝ) : ℂ) •
        (augG0 N nA *ᵥ augVec (solution A b) β) -
      (((vnorm (solution A b) / Real.sqrt (vnorm (solution A b) ^ 2 + β ^ 2)) *
          (β / (vnorm (solution A b) * Real.sqrt (vnorm (solution A b) ^ 2 + β ^ 2))) : ℝ) : ℂ) •
        (augG0 N nA *ᵥ augVec (solution A b) (((-(vnorm (solution A b) ^ 2 / β)) : ℝ) : ℂ)) ∧
    -- (101), second line
    augG0 N nA *ᵥ augVec 0 1 =
      (((β / Real.sqrt (vnorm (solution A b) ^ 2 + β ^ 2)) *
          (1 / Real.sqrt (vnorm (solution A b) ^ 2 + β ^ 2)) : ℝ) : ℂ) •
        (augG0 N nA *ᵥ augVec (solution A b) β) -
      ((vnorm (solution A b) / Real.sqrt (vnorm (solution A b) ^ 2 + β ^ 2) : ℝ) : ℂ) •
        ((augPi0 N nA * augPi1 β OA Ob) *ᵥ
          (((Real.sqrt (β ^ 2 + 1) / (vnorm (solution A b) *
              Real.sqrt (vnorm (solution A b) ^ 2 + β ^ 2)) : ℝ) : ℂ) •
            (augG1 β OA Ob *ᵥ ((A⁻¹)ᴴ *ᵥ solution A b)))) ∧
    -- the first term lies in `Im(Π₀) ∩ Ker(Π₁)`
    augPi0 N nA *ᵥ (augG0 N nA *ᵥ augVec (solution A b) β) = augG0 N nA *ᵥ augVec (solution A b) β ∧
    augPi1 β OA Ob *ᵥ (augG0 N nA *ᵥ augVec (solution A b) β) = 0 ∧
    -- the two terms are orthogonal (the second lies in `Im(Π₀Π₁)` by its form)
    star (augG0 N nA *ᵥ augVec (solution A b) β) ⬝ᵥ
      ((augPi0 N nA * augPi1 β OA Ob) *ᵥ (augG1 β OA Ob *ᵥ ((A⁻¹)ᴴ *ᵥ solution A b))) = 0 := by sorry

end BeyondKappaQLS

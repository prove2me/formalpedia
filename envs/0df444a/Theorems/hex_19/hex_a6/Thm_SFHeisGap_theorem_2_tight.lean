-- Prove2me | Theorems.hex_19.hex_a6.Thm_SFHeisGap_theorem_2_tight
-- name    : SFHeisGap.theorem_2_tight
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:40.938537+00:00
-- url     : https://prove2.me/theorems/19a6c4d2-d4a2-5b6a-8792-69f2c56f39c3
-- title:
--   Tightness of Eq. (7) — $K=\lambda_1|0\rangle\langle0|+\lambda_2|1\rangle\langle1|$ has Lee-Yang radius exactly $1/\sqrt\alpha$, $\alpha=\lambda_2/\lambda_1$
-- statement:
--   Let $n=1$, $\lambda_1\ge\lambda_2>0$, $K=\lambda_1|0\rangle\langle0|+\lambda_2|1\rangle\langle1|$ and $\alpha=\lambda_2/\lambda_1$. Then the generating polynomial of the flattened tensor is $f_K(z)=\lambda_1(1+\alpha z_1z_2)$; $z_1=z_2=i/\sqrt\alpha$ gives $f_K(z)=0$; $f_K(z)\neq0$ whenever $|z_1|,|z_2|<1/\sqrt\alpha$, i.e. $K\in LY(1/\sqrt\alpha)$; and $K\notin LY(r')$ for every $r'>1/\sqrt\alpha$. Thus $K$ has Lee-Yang radius $r=1/\sqrt\alpha$ and $\lambda_2/\lambda_1=\alpha=r^{-2}$, saturating Eq. (7).
--
--   Differences from the source:
--   - reading: λ_1, λ_2 with α = λ_2/λ_1 and radius 1/√α (no sign condition stated) → λ_1 ≥ λ_2 > 0; reason: 1/√α must be a positive real radius, so α > 0; λ_1 ≥ λ_2 is the ordering of Theorem 2 (α < 1, i.e. 1/√α > 1 where Eq. (7) applies, when λ_1 > λ_2; the radius claims hold also at λ_1 = λ_2)
--   - encoding: K has Lee-Yang radius r = 1/√α → K ∈ LY(1/√α) and K ∉ LY(r') for every r' > 1/√α; reason: the Lee-Yang radius is the largest r with K ∈ LY(r); the two clauses say exactly that
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Tightness of Eq. (7) (n = 1 example), p. 5

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Tightness of Eq. (7)** (arXiv:2607.14401v1, p. 5). Let `n = 1`, `λ_1 ≥ λ_2 > 0`,
`K = λ_1|0⟩⟨0| + λ_2|1⟩⟨1|` and `α = λ_2/λ_1`. The generating polynomial of the flattened tensor is
`f_K(z) = λ_1(1 + α z_1 z_2)`; `z_1 = z_2 = i/√α` is a zero; `f_K(z) ≠ 0` whenever
`|z_1|, |z_2| < 1/√α`, i.e. `K ∈ LY(1/√α)`; and `K ∉ LY(r')` for every `r' > 1/√α`, so `K` has
Lee-Yang radius `r = 1/√α`. Equivalently `λ_2/λ_1 = α = r^{−2}`, saturating Eq. (7). -/
theorem theorem_2_tight (lam1 lam2 : ℝ) (h12 : lam2 ≤ lam1) (h2 : 0 < lam2) :
    let K : QOp 1 := Matrix.diagonal fun x => if x 0 = 0 then (lam1 : ℂ) else (lam2 : ℂ)
    let α : ℝ := lam2 / lam1
    (∀ z : Fin (1 + 1) → ℂ, genPoly (flatten K) z = (lam1 : ℂ) * (1 + (α : ℂ) * z 0 * z 1)) ∧
      genPoly (flatten K) ![Complex.I / (Real.sqrt α : ℂ), Complex.I / (Real.sqrt α : ℂ)] = 0 ∧
      IsLY (1 / Real.sqrt α) (flatten K) ∧
      (∀ r' : ℝ, 1 / Real.sqrt α < r' → ¬ IsLY r' (flatten K)) ∧
      lam2 / lam1 = (1 / Real.sqrt α) ^ (-2 : ℤ) := by sorry

end SFHeisGap

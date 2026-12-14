-- Prove2me | Theorems.hex_0e.hex_d6.Thm_CatalyticLorenzRE_appC3_not_additive
-- name    : CatalyticLorenzRE.appC3_not_additive
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:23.690486+00:00
-- url     : https://prove2.me/theorems/0ed6d729-5c59-555c-8455-182130d9ed18
-- title:
--   Appendix C 3 — D⋆ = log₂((2^{D₁} + 2^{D₂})/2) is normalized, monotone, Lorenz continuous and fully expansible but not additive
-- statement:
--   **Appendix C 3.** $D_\star(p\|q)=\log_2\frac{2^{D_1(p\|q)}+2^{D_2(p\|q)}}2$ is monotone under classical relative majorization (DPI) and under the classical Lorenz order, $D_\star(p\|p)=0$, is Lorenz continuous, satisfies (C.1) $D_\star((1,0)\|(t,1-t))=-\log_2t$ ($0<t\le1$), is expansible on uniform distributions, its associated entropy is expansible for every distribution, and for every finite classical $X=(p,q)$, $D_\star(p^{\otimes2}\|q^{\otimes2})-2D_\star(p\|q)=\log_2\left(1+\frac{(a-b)^2}{(a+b)^2}\right)$ with $a=2^{D_1(p\|q)}$, $b=2^{D_2(p\|q)}$, which is positive when $D_1(p\|q)\ne D_2(p\|q)$.
--
--   Differences from the source:
--   - encoding: classical pair X = (p,q) on a finite alphabet, identified with the diagonal pair (p. 4); classical restriction → `CPair` on `Fin n` with the diagonal embedding `CPair.toPair`; `restr D X = D (diag p, diag q)`; "finite classical" = `CPair.IsFin` (p, q ∈ Prob(n), supp p ⊆ supp q); reason: the paper's identification of classical pairs with diagonal pairs; every finite alphabet is some Fin n
--   - reading: classical Rényi divergences, D_min, D_max (not printed; [51]) → D_α = (α−1)⁻¹ log₂ Σ_{q>0} p^α q^{1−α} (α ≠ 1), D₁ = Σ p log₂(p/q), D_min = −log₂ q(supp p), D_max = log₂ max_{q>0} p/q; reason: the standard definitions of [51], which the paper cites
--   - encoding: uniform continuity on L_R in ‖h_X − h_Y‖∞ (Definition 3) → `LorenzCont`: ∀ R ⩾ 1, ∀ ε > 0, ∃ δ > 0, X, Y ∈ L_R with |h_X(γ) − h_Y(γ)| ⩽ δ for all γ ⩾ 0 give |D X − D Y| ⩽ ε; reason: equivalent form of uniform continuity in the sup distance (non-strict inequalities after halving δ, ε)
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Appendix C 3 (expansibility does not imply additivity), p. 17

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Appendix C 3** (Expansibility does not imply additivity; arXiv:2607.01712v4, App. C 3, (C.8)
and (C.10), p. 17). `D⋆(p‖q) = log₂((2^{D₁(p‖q)} + 2^{D₂(p‖q)})/2)` obeys classical DPI and Lorenz
monotonicity, vanishes on identical distributions, is Lorenz continuous, satisfies (C.1) and
expansibility on uniform distributions, has an associated entropy expansible for every
distribution, and `D⋆(p^{⊗2}‖q^{⊗2}) - 2D⋆(p‖q) = log₂(1 + (a-b)²/(a+b)²)` with
`a = 2^{D₁(p‖q)}`, `b = 2^{D₂(p‖q)}`, which is `> 0` whenever `D₁(p‖q) ≠ D₂(p‖q)`. -/
theorem appC3_not_additive :
    ClassRelMajMono Dstar ∧ ClassLorenzMono Dstar ∧
    (∀ (n : ℕ) (p : Fin n → ℝ), IsProb p → Dstar ⟨n, p, p⟩ = 0) ∧
    LorenzCont Dstar ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 → Dstar (CPair.binary t) = -Real.logb 2 t) ∧
    ExpansibleUnif Dstar ∧ Expansible Dstar ∧
    ∀ X : CPair, X.IsFin →
      Dstar (X.tensor X) - 2 * Dstar X =
          Real.logb 2 (1 + ((2 : ℝ) ^ renyiCl 1 X - (2 : ℝ) ^ renyiCl 2 X) ^ 2 /
            ((2 : ℝ) ^ renyiCl 1 X + (2 : ℝ) ^ renyiCl 2 X) ^ 2) ∧
        (renyiCl 1 X ≠ renyiCl 2 X → 0 < Dstar (X.tensor X) - 2 * Dstar X) := by sorry

end CatalyticLorenzRE

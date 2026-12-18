-- Prove2me | Theorems.hex_1e.hex_5d.Thm_DecCosetMoE_lemma_13
-- name    : DecCosetMoE.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:42.158439+00:00
-- url     : https://prove2.me/theorems/1e5d6077-f3a6-5969-a578-5ca2aaf0f483
-- title:
--   Lemma 13 (Positive-part bound)
-- statement:
--   Let $E_B,E_C,E_{BC}$ be Hermitian operators on a finite-dimensional Hilbert space and $G=\frac12(E_B+E_C+E_{BC}-I)$. If (1) $\Gamma_{a,c}=\frac14(I+aE_B+cE_C+acE_{BC})\succeq0$ for all $a,c\in\{\pm1\}$ and (2) there is $\gamma\ge0$ with $\|E_BE_{BC}^\ell E_C\|_\infty\le\gamma$ for every integer $\ell\ge0$, then the positive part satisfies $\|G_+\|_\infty^2\le\gamma$.
--
--   Differences from the source:
--   - encoding: signs a, c ∈ {+1, −1} → (−1)^α, (−1)^β with α, β ∈ 𝔽₂; reason: the same four sign pairs
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Lemma 13, p. 68

import Mathlib
import Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace DecCosetMoE

/-- **Lemma 13 (Abstracted from the positive-part bound, [AS26, Proposition 3.8])**
(arXiv:2608.18841v2, Lemma 13, p. 68). Let `E_B, E_C, E_BC` be Hermitian operators on a
finite-dimensional Hilbert space and `G := (1/2)(E_B + E_C + E_BC − I)`. Suppose (1) for every
`a, c ∈ {+1, −1}`, `Γ_{a,c} := (1/4)(I + a E_B + c E_C + ac E_BC) ⪰ 0`, and (2) there is `γ ≥ 0`
with `‖E_B E_BC^ℓ E_C‖_∞ ≤ γ` for every integer `ℓ ≥ 0`. Then the positive part `G_+` satisfies
`‖G_+‖_∞² ≤ γ`. (The signs `a, c` are written `(−1)^α, (−1)^β` with `α, β ∈ 𝔽₂`.) -/
theorem lemma_13 {ι : Type} [Fintype ι] [DecidableEq ι] (EB EC EBC : Matrix ι ι ℂ)
    (hB : EB.IsHermitian) (hC : EC.IsHermitian) (hBC : EBC.IsHermitian)
    (hΓ : ∀ α β : ZMod 2,
      ((1 / 4 : ℂ) • (1 + sgn α • EB + sgn β • EC + (sgn α * sgn β) • EBC)).PosSemidef)
    (γ : ℝ) (hγ : 0 ≤ γ) (hnorm : ∀ l : ℕ, opNormInf (EB * EBC ^ l * EC) ≤ γ) :
    opNormInf (posPart ((1 / 2 : ℂ) • (EB + EC + EBC - 1))) ^ 2 ≤ γ := by sorry

end DecCosetMoE

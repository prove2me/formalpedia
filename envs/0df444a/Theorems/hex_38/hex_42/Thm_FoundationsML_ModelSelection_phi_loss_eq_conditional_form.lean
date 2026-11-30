-- Prove2me | Theorems.hex_38.hex_42.Thm_FoundationsML_ModelSelection_phi_loss_eq_conditional_form
-- name    : FoundationsML.ModelSelection.phi_loss_eq_conditional_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:21:03.960074+00:00
-- url     : https://prove2.me/theorems/38425f82-5a76-554b-af42-9076f5eeca0c
-- title:
--   Eq. (4.10): $\mathcal L_\Phi(h)=\mathbb E_{D_X}[\eta\Phi(-h)+(1-\eta)\Phi(h)]$
-- statement:
--   The expected $\Phi$-loss expressed through $\eta$, Eq. (4.10).
--
--   Let $D_X$ be a probability distribution on a measurable space $X$, $\eta:X\to[0,1]$ measurable, and $D$ a distribution on $X\times\{-1,+1\}$ with marginal $D_X$ and conditional label probability $\eta(x)=\mathbb P[y=+1\mid x]$, i.e. $D(A\times\{+1\})=\int_A\eta\,dD_X$ and $D(A\times\{-1\})=\int_A(1-\eta)\,dD_X$ for all measurable $A\subseteq X$. Let $\Phi:\mathbb R\to\mathbb R$ and $h:X\to\mathbb R$ be measurable, with $|\Phi(-h(x))|\le M$ and $|\Phi(h(x))|\le M$ for all $x$. Then
--   $$\mathcal L_\Phi(h)=\mathbb E_{(x,y)\sim D}\big[\Phi(-y\,h(x))\big]=\mathbb E_{x\sim D_X}\big[\eta(x)\Phi(-h(x))+(1-\eta(x))\Phi(h(x))\big].$$
--
--   This is Eq. (4.10). It shows $\mathcal L_\Phi(h)=\mathbb E_{x\sim D_X}[L_\Phi(x,h(x))]$ with the pointwise loss $L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$, which is the starting point for the Bayes solution $h^*_\Phi$, Proposition 4.6 and Theorem 4.7.
--
--   **Formalization Note.** Labels are encoded as `Bool` (`true` for $+1$, `false` for $-1$). Boundedness of $\Phi\circ(\pm h)$ guarantees integrability; it holds, for example, when $h$ is bounded and $\Phi$ is continuous.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, p. 75, Eq. (4.10)

import Mathlib

open MeasureTheory Set

namespace FoundationsML.ModelSelection

/-- Eq. (4.10) (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine Learning*, 2nd ed.,
2018, Section 4.7, p. 75): for a distribution `D` on `X × {−1,+1}` with marginal `D_X` and
`η(x) = P[y = +1 | x]`, and `Φ ∘ (±h)` bounded, the expected `Φ`-loss is
`L_Φ(h) = E_{(x,y)∼D}[Φ(−y h(x))] = E_{x∼D_X}[η(x) Φ(−h(x)) + (1 − η(x)) Φ(h(x))]`. -/
theorem phi_loss_eq_conditional_form {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (D : Measure (X × Bool))
    (hD_pos : ∀ A, MeasurableSet A → D (A ×ˢ {true}) = ∫⁻ x in A, ENNReal.ofReal (η x) ∂DX)
    (hD_neg : ∀ A, MeasurableSet A →
      D (A ×ˢ {false}) = ∫⁻ x in A, ENNReal.ofReal (1 - η x) ∂DX)
    (Φ : ℝ → ℝ) (hΦ : Measurable Φ) (h : X → ℝ) (hh : Measurable h) (M : ℝ)
    (hM : ∀ x, |Φ (-h x)| ≤ M ∧ |Φ (h x)| ≤ M) :
    ∫ p, Φ (-((if p.2 then (1 : ℝ) else -1) * h p.1)) ∂D =
      ∫ x, (η x * Φ (-h x) + (1 - η x) * Φ (h x)) ∂DX := by sorry

end FoundationsML.ModelSelection

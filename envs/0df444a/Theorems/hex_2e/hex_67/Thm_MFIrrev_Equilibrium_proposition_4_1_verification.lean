-- Prove2me | Theorems.hex_2e.hex_67.Thm_MFIrrev_Equilibrium_proposition_4_1_verification
-- name    : MFIrrev.Equilibrium.proposition_4_1_verification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:17:01.583089+00:00
-- url     : https://prove2.me/theorems/2e67764d-2844-5a36-9e4f-e61b3ac37fd0
-- title:
--   Proposition 4.1, optimality step: $J(I^\star)=w\ge J(I)$
-- statement:
--   Assume the standing conditions of §2 and Assumption 2.1, fix $Q\in(0,\infty)^2$, $\eta_i=\varphi_i+\zeta_iQ_i^{-\alpha}$, and let $w$ and $a=(a_1,a_2)\in(0,\infty)^2$ be as in Proposition 4.1:
--
--   1. $w(\cdot,i)\in C^2(\mathbb R_+)$ with $|w(x,i)|\le K(1+|x|^2)$;
--   2. $\{w'(x,i)<\kappa\}=\{x>a_i\}$ for $x>0$ (4.9);
--   3. $w$ solves the free-boundary problem (4.10): $(\mathcal L-\rho)w+\eta_ix-cx^2\le0$ for $x<a_i$, $=0$ for $x\ge a_i$, $w'(x,i)=\kappa$ for $x\le a_i$ and $w'(x,i)<\kappa$ for $x>a_i$.
--
--   Then for every $x>0$ and every initial regime $i$, the barrier control $I^\star$ of (4.11) at $a$ attains $w$ and no admissible control does better:
--
--   $$J_{(x,i)}(I^\star,Q)=w(x,i),\qquad J_{(x,i)}(I,Q)\le w(x,i)\quad\text{for every }I\in\mathcal A .$$
--
--   This is the optimality step of the verification theorem, Proposition 4.1 (its admissibility step is stated separately); together they give $V\equiv w$ with $I^\star$ optimal.
--
--   **Formalization Note** Regimes are `Fin 2` (index `0` = regime 1). The hypotheses are exactly those of `proposition_4_1`; only the conclusion `IsAdmissible m P S x i (barrier m S a x)` is removed.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Proposition 4.1, p. 14, and Appendix A, proof of Proposition 4.1, step 'Optimality', pp. 26–27 (Itô–Meyer formula (A.5)–(A.6) and the verification argument)

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem proposition_4_1_verification (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (h49 : ∀ j, ∀ y : ℝ, 0 < y → (deriv (fun z => w z j) y < m.κ ↔ a j < y))
    (h410_1 : ∀ j, ∀ y : ℝ, 0 < y → y < a j →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 ≤ 0)
    (h410_2 : ∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 = 0)
    (h410_3 : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y - m.κ = 0)
    (h410_4 : ∀ j, ∀ y : ℝ, 0 < y → a j < y → deriv (fun z => w z j) y - m.κ < 0) :
    ∀ x : ℝ, 0 < x → ∀ i : Fin 2,
      J m P S x i Q (barrier m S a x) = w x i ∧
      ∀ I, IsAdmissible m P S x i I → J m P S x i Q I ≤ w x i := by sorry
end MFIrrev.Equilibrium

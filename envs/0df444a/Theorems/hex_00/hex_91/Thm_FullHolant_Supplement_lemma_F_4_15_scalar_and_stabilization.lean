-- Prove2me | Theorems.hex_00.hex_91.Thm_FullHolant_Supplement_lemma_F_4_15_scalar_and_stabilization
-- name    : FullHolant.Supplement.lemma_F_4_15_scalar_and_stabilization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:14:43.95132+00:00
-- url     : https://prove2.me/theorems/0091b9bc-60f4-51d6-bbe5-f5a0e5cc9003
-- title:
--   Lemma F.4.15 — the ARS scalar $c=1+\rho$ (or $i$), $B_rX=\mathrm{diag}(1,r)$, and stabilization of the parameter chain $R_i$
-- statement:
--   1. **The ARS scalar.** Let $\rho \in \mathbb C$ with $\rho\bar\rho = 1$ and $\rho \neq -1$. Then $c = 1 + \rho$ is nonzero and
--   $$\frac{c}{\bar c} = \rho .$$
--   2. **The case $\rho = -1$.** For $c = i$ one has $c/\bar c = -1$.
--   3. **Transfer of $B_r$.** With $B_r = \begin{pmatrix} 0 & 1 \\ r & 0 \end{pmatrix}$ and $X = \begin{pmatrix} 0 & 1 \\ 1 & 0\end{pmatrix}$,
--   $$B_r X = \mathrm{diag}(1, r).$$
--   4. **Stabilization.** Let $\alpha$ be a finite set (in the paper, the roots of unity of the number field $L$), let $\Phi$ be a monotone operation on subsets of $\alpha$, and let $R_{i+1} = \Phi(R_i)$ with $R_0 \subseteq R_1$. Then the chain is increasing,
--   $$R_0 \subseteq R_1 \subseteq R_2 \subseteq \cdots,$$
--   and it stabilizes: there is $i_0$ with $R_i = R_{i_0}$ for all $i \ge i_0$.
--
--   In Lemma F.4.15, items 1–2 turn a relation $h(x) = \rho\,\overline{h(\bar x)}$ into projective ARS with an explicit scalar $c$, so that $c^{-1}h$ is ARS. Item 3 identifies the transfer of each generated binary with a root-of-unity parameter $r$. Item 4 shows that the generating process of root-of-unity parameter sets terminates at a finite stage, so the binary family $\{B_\omega : \omega \in \mu_k\}$ is fixed and every gadget construction used afterwards is finite.
--
--   **Formalization Note.** In item 4, parameter sets are `Finset`s of a `Fintype`, and stabilization follows from the ascending chain condition on a finite lattice.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.4.15 ('ρ = h_0(x)/\overline{h_0(x̄)} ∈ Q^×, ρρ̄ = 1. Set c = 1 + ρ if ρ ≠ −1, and set c = i if ρ = −1. Then c ∈ Q^× and c/c̄ = ρ' on p.F-20; 'B_r = (0 1; r 0), B_r X = diag(1, r) ... Inductively, R_i = Φ(R_{i−1}) ⊆ Φ(R_i) = R_{i+1}. Equality at one stage forces equality thereafter by the same operation. Every R_i lies in the group of roots of unity of L, which is finite. Consequently this increasing chain stabilizes at some finite stage i_0' on p.F-21), PDF pp.38–39.

import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace FullHolant.Supplement

theorem lemma_F_4_15_scalar_and_stabilization :
    (∀ ρ : ℂ, ρ * (starRingEnd ℂ) ρ = 1 → ρ ≠ -1 →
      1 + ρ ≠ 0 ∧ (1 + ρ) / (starRingEnd ℂ) (1 + ρ) = ρ) ∧
    (Complex.I / (starRingEnd ℂ) Complex.I = -1) ∧
    (∀ r : ℂ, (!![0, 1; r, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = !![1, 0; 0, r]) ∧
    (∀ {α : Type} [Fintype α] [DecidableEq α] (Φ : Finset α → Finset α) (R : ℕ → Finset α),
      Monotone Φ → (∀ i, R (i + 1) = Φ (R i)) → R 0 ⊆ R 1 →
      Monotone R ∧ ∃ i₀, ∀ i, i₀ ≤ i → R i = R i₀) := by sorry

end FullHolant.Supplement

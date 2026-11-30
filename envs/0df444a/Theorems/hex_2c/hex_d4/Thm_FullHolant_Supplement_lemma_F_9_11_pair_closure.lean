-- Prove2me | Theorems.hex_2c.hex_d4.Thm_FullHolant_Supplement_lemma_F_9_11_pair_closure
-- name    : FullHolant.Supplement.lemma_F_9_11_pair_closure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:54:59.953635+00:00
-- url     : https://prove2.me/theorems/2cd449f4-63cf-56bf-89e0-e42c4934bec2
-- title:
--   Lemma F.9.11 — closing one opposite pair gives coefficients $AB+c^2$ and $2c^2$, the case $AB=-c^2$, and the minor $2c^2(AB-c^2)$
-- statement:
--   Let $A, B, c \in \mathbb C$ with $c \neq 0$. In the two-copy construction of Lemma F.9.11, the logical coefficient tensor on the four independent pair-choice bits $y = (y_1, y_2, y_3, y_4) \in \{0,1\}^4$ is
--   $$H(y) = \begin{cases} AB, & y = 0^4 \text{ or } 1^4,\\ c^2, & \text{otherwise}.\end{cases}$$
--   Closing the fourth pair by an $X$-edge sums over its pair-choice bit.
--
--   1. **Coefficients after closing.** For $(y_1, y_2, y_3) \in \{0,1\}^3$,
--   $$H(y_1y_2y_3 0) + H(y_1y_2y_3 1) = \begin{cases} AB + c^2, & y_1 = y_2 = y_3,\\ 2c^2, & \text{otherwise}.\end{cases}$$
--   2. **The case $AB = -c^2$.** The closed output vanishes exactly at the two complementary strings $000$ and $111$ and is nonzero at the other six. Its support therefore omits two of the eight choices of one endpoint from each remaining pair.
--   3. **The minor.**
--   $$\det\begin{pmatrix} AB + c^2 & 2c^2 \\ 2c^2 & 2c^2 \end{pmatrix} = 2c^2\,(AB - c^2).$$
--
--   In the proof of Lemma F.9.11, item 2 shows that $AB = -c^2$ gives a nonzero output outside $\mathcal B_\times$. Otherwise the support is the full matching coset, and item 3 shows that the logical coefficient tensor has a nonvanishing $2\times 2$ minor unless $AB = c^2$. Either way the first outcome holds, or $AB = c^2$, which is Equation (F.47).
--
--   **Formalization Note.** Pair-choice bits are `Bool`, and $H$ is a function of four bits specified by the hypothesis `hH`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.11 ('their logical coefficient tensor on the four independent pair-choice bits is H(y) = AB if y = 0^4 or 1^4, c^2 otherwise. Close one of these four pairs by an X-edge. On the three remaining matching bits the two coefficients at complementary strings are AB + c^2, whereas the other six coefficients are 2c^2. If AB = −c^2, the output is nonzero but its support omits two of the eight choices ... det((AB + c^2, 2c^2), (2c^2, 2c^2)) = 2c^2(AB − c^2)'), p.F-66 (PDF p.84).

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace FullHolant.Supplement

theorem lemma_F_9_11_pair_closure (A B c : ℂ) (hc : c ≠ 0) (H : Bool → Bool → Bool → Bool → ℂ)
    (hH : ∀ y₁ y₂ y₃ y₄ : Bool, H y₁ y₂ y₃ y₄ =
      if (y₁ = y₂ ∧ y₂ = y₃ ∧ y₃ = y₄) then A * B else c ^ 2) :
    (∀ y₁ y₂ y₃ : Bool, H y₁ y₂ y₃ false + H y₁ y₂ y₃ true =
      if (y₁ = y₂ ∧ y₂ = y₃) then A * B + c ^ 2 else 2 * c ^ 2) ∧
    (A * B = -c ^ 2 → ∀ y₁ y₂ y₃ : Bool,
      (H y₁ y₂ y₃ false + H y₁ y₂ y₃ true ≠ 0 ↔ ¬ (y₁ = y₂ ∧ y₂ = y₃))) ∧
    ((A * B + c ^ 2) * (2 * c ^ 2) - (2 * c ^ 2) * (2 * c ^ 2) = 2 * c ^ 2 * (A * B - c ^ 2)) := by sorry

end FullHolant.Supplement

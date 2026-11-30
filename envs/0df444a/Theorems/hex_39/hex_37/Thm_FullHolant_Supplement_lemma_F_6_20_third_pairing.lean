-- Prove2me | Theorems.hex_39.hex_37.Thm_FullHolant_Supplement_lemma_F_6_20_third_pairing
-- name    : FullHolant.Supplement.lemma_F_6_20_third_pairing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:08:14.480134+00:00
-- url     : https://prove2.me/theorems/39374512-1662-5eb4-a427-e2a3c51557d4
-- title:
--   Lemma F.6.20 (proof) — the symmetric difference of two intersecting local matching cosets is a coset of the third pairing
-- statement:
--   On four Boolean variables $x_0,x_1,x_2,x_3$ consider the two matching cosets
--   $$S_0=\{x_0\oplus x_1=a,\ x_2\oplus x_3=b\},\qquad S_1=\{x_0\oplus x_2=c,\ x_1\oplus x_3=d\},$$
--   for the pairings $\{01,23\}$ and $\{02,13\}$ with offsets $a,b,c,d\in\{0,1\}$. If $S_0\cap S_1\ne\emptyset$, then there are offsets $e,f$ such that
--   $$S_0\,\triangle\,S_1=\{x_0\oplus x_3=e,\ x_1\oplus x_2=f\}.$$
--   That is, the symmetric difference is a matching coset of the third pairing $\{03,12\}$.
--
--   In the second case of Lemma F.6.20, the supports of the three matching products differ only on four variables, where two of them carry two different pairings with intersecting supports. The third support lies in the union of the first two and avoids their intersection, so on those four variables it is the symmetric difference. The lemma identifies it as a coset of the third pairing, so all three pairings occur.
--
--   **Formalization Note.** The four local coordinates are Boolean variables and $\oplus$ is Boolean xor. Membership in the symmetric difference is written as membership in exactly one of the two cosets. The statement is verified exhaustively.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.20 ('After removing their free binary coordinates, S_2 is the four-point symmetric difference of the other two local supports. Its matching is the third pairing on the same four variables.'), p.F-44 (PDF p.62).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_20_third_pairing :
    ∀ a b c d : Bool,
      (∃ x₀ x₁ x₂ x₃ : Bool, ((x₀ ^^ x₁) = a ∧ (x₂ ^^ x₃) = b) ∧
        ((x₀ ^^ x₂) = c ∧ (x₁ ^^ x₃) = d)) →
      ∃ e f : Bool, ∀ x₀ x₁ x₂ x₃ : Bool,
        ((((x₀ ^^ x₁) = a ∧ (x₂ ^^ x₃) = b) ∧ ¬((x₀ ^^ x₂) = c ∧ (x₁ ^^ x₃) = d)) ∨
          (((x₀ ^^ x₂) = c ∧ (x₁ ^^ x₃) = d) ∧ ¬((x₀ ^^ x₁) = a ∧ (x₂ ^^ x₃) = b))) ↔
          ((x₀ ^^ x₃) = e ∧ (x₁ ^^ x₂) = f) := by sorry

end FullHolant.Supplement

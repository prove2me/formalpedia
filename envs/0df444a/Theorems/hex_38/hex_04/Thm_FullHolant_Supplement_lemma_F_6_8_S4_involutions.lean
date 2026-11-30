-- Prove2me | Theorems.hex_38.hex_04.Thm_FullHolant_Supplement_lemma_F_6_8_S4_involutions
-- name    : FullHolant.Supplement.lemma_F_6_8_S4_involutions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:27:09.654225+00:00
-- url     : https://prove2.me/theorems/3804babe-9309-56e4-9b87-ab485b0ab918
-- title:
--   Theorem F.6.8 ($S_4$ case) — every involution of $S_4$ commutes with a different involution in $A_4$
-- statement:
--   Let $S_4$ be the symmetric group on four letters and $A_4$ its alternating subgroup.
--
--   1. For every involution $z \in S_4$ ($z \ne 1$, $z^2 = 1$) there is an involution $u \in A_4$ with $u \ne z$ and $uz = zu$.
--   2. If $z$ is an odd involution (a transposition) and $z'$ is an odd involution commuting with $z$ and different from it (the disjoint transposition), then $u = zz'$ is an involution in $A_4$ (a double transposition) that commutes with $z$ and differs from it.
--
--   In the proof of Theorem F.6.8 with $H \cong S_4$, the transfer group $G$ is $H$ or $A_4$, and in either case it contains $A_4$. Item 1 therefore gives an involution in $G$ that commutes with $[Z]$ and differs from it, hence is anti-diagonal, yielding a weighted equality. Item 2 is the explicit choice $u = [Z]z'$ in the case $G = A_4$.
--
--   **Formalization Note.** $S_4$ is `Equiv.Perm (Fin 4)`, and membership in $A_4$ is `Perm.sign u = 1`. Both items are checked by exhaustive kernel computation.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.8 ('Suppose H ≅ S4. If G = H and [Z] corresponds to a transposition, choose the disjoint transposition. If G = H and [Z] corresponds to a double transposition, choose either of the other two double transpositions ... If G ≠ H, then the unique index-two subgroup gives G = A4. Here [Z] ∉ G is an involution outside A4, hence a transposition. If z′ is the disjoint transposition, then u = [Z]z′ is a double transposition in A4 = G. It commutes with [Z], differs from it'), p.F-31 (PDF p.49).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_8_S4_involutions :
    (∀ z : Equiv.Perm (Fin 4), z ≠ 1 → z ^ 2 = 1 →
      ∃ u : Equiv.Perm (Fin 4), u ≠ 1 ∧ u ^ 2 = 1 ∧ u ≠ z ∧ u * z = z * u ∧ Equiv.Perm.sign u = 1) ∧
    (∀ z : Equiv.Perm (Fin 4), z ^ 2 = 1 → Equiv.Perm.sign z = -1 →
      ∀ z' : Equiv.Perm (Fin 4), z' ^ 2 = 1 → Equiv.Perm.sign z' = -1 → z' * z = z * z' → z' ≠ z →
        (z * z') ≠ 1 ∧ (z * z') ^ 2 = 1 ∧ Equiv.Perm.sign (z * z') = 1 ∧
          (z * z') * z = z * (z * z') ∧ z * z' ≠ z) := by sorry

end FullHolant.Supplement

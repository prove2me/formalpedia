-- Prove2me | Theorems.hex_28.hex_6e.Thm_FullHolant_Supplement_lemma_F_3_2_affine_phase
-- name    : FullHolant.Supplement.lemma_F_3_2_affine_phase
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:46:33.76121+00:00
-- url     : https://prove2.me/theorems/286e7e2a-1ff5-5e91-a7c1-062f0ba74acb
-- title:
--   §F.3.2 (F.6) — a fourth-root phase of a parity is a $\mathbb Z_4$ quadratic with even mixed coefficients: $i^{w \bmod 2} = i^{w}(-1)^{\binom w2}$
-- statement:
--   This lemma is the computation behind the equivalence of the two descriptions of the phase $i^{Q(x)}$ in the affine class $\mathcal A$ (Equation (F.6)).
--
--   An affine linear form over $\mathbb F_2$, interpreted as a $\{0,1\}$-valued integer, is the parity $w \bmod 2$ of the number $w$ of selected bits equal to $1$ (shifted by the constant term).
--
--   1. **Parity phase.** For every $w \in \mathbb N$,
--   $$i^{\,w \bmod 2} = i^{\,w}\,(-1)^{\binom w2}.$$
--   With $w = \sum_j x_j$ and $\binom w2 = \sum_{j<k} x_j x_k$, this says $i^{[x_1 \oplus \cdots \oplus x_m]} = i^{\sum_j x_j + 2\sum_{j<k} x_j x_k}$. The exponent is a $\mathbb Z_4$ quadratic whose mixed coefficients are all $2$, hence even.
--   2. **Two-bit form.** For bits $a, b \in \{0,1\}$,
--   $$i^{\,a \oplus b} = i^{\,a}\, i^{\,b}\, (-1)^{ab}.$$
--
--   So a product of fourth-root phases of affine linear forms is $i^{Q(x)}$ for a quadratic $Q$ over $\mathbb Z_4$ with even mixed coefficients, which is the form required in (F.6).
--
--   **Formalization Note.** Bits are `Bool`, interpreted via `Bool.toNat`.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.3.2, Eq. (F.6) and the following sentence ('Q : F_2^r → Z_4 ... is represented by a multilinear polynomial over Z_4 of degree at most two whose mixed coefficients are even. Equivalently, the phase is a product of fourth-root phases of affine linear forms interpreted as {0,1}-valued integers.'), p.F-11 (PDF p.29).

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

open Complex

namespace FullHolant.Supplement

theorem lemma_F_3_2_affine_phase :
    (∀ w : ℕ, I ^ (w % 2) = I ^ w * (-1) ^ (w.choose 2)) ∧
    (∀ a b : Bool, I ^ (xor a b).toNat = I ^ a.toNat * I ^ b.toNat * (-1) ^ (a.toNat * b.toNat)) := by sorry

end FullHolant.Supplement

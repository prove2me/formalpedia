-- Prove2me | Theorems.hex_38.hex_63.Thm_FullHolant_Supplement_lemma_F_9_13_rm8_occurrence_all_orientations
-- name    : FullHolant.Supplement.lemma_F_9_13_rm8_occurrence_all_orientations
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:16:15.247854+00:00
-- url     : https://prove2.me/theorems/38630547-c36f-577a-86d4-90312bc36acb
-- title:
--   Lemma F.9.13 (proof) — the $\mathrm{RM}_8$ occurrence identity for every ordered pair, with pair orientations following $(p,q)$
-- statement:
--   Index the eight variables by the points $t\in\mathbb F_2^3$, numbered $0,\dots,7$ by their binary digits, and let $\mathrm{RM}_8$ be the indicator of the first-order Reed–Muller code $\mathrm{RM}(1,3)$ (Equation (F.43)). Let $b$ be one of the ordered Bell signatures
--   $$I=\begin{pmatrix}1&0\\0&1\end{pmatrix},\quad X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad Y=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.$$
--   For any two distinct variables $p\ne q$ put $h=p\oplus q$. Then for every assignment $y$ of the six remaining variables,
--   $$\sum_{u,v}b(u,v)\,\mathrm{RM}_8(y,\ x_p=u,\ x_q=v)=\prod_{\substack{t\notin\{p,q\}\\ t<t\oplus h}}\begin{cases}b(y_t,\,y_{t\oplus h}),&p<q,\\ b(y_{t\oplus h},\,y_t),&p>q.\end{cases}$$
--
--   In words: attaching $b$ in the orientation $(p,q)$ leaves exactly $b^{\otimes3}$, with scalar $1$, on the three translation pairs $\{t,t\oplus h\}$, where each pair is oriented the same way as $(p,q)$ relative to the index order. This extends the published case $p<q$ (`lemma_F_9_13_rm8_occurrence_identity`) to all ordered pairs. For the symmetric signatures $I,X,Z$ the orientation is immaterial. For the antisymmetric $Y$, keeping the increasing orientation when $p>q$ would cost the scalar $-1$, which is the known nonzero scalar allowed in the occurrence reduction of Lemma F.9.13.
--
--   **Formalization Note.** Bits are Booleans, $\oplus$ on indices is bitwise xor on `Fin 8`, and code membership is the existence of $a\in\mathbb F_2$, $w\in\mathbb F_2^3$ with $x_t=a+w\cdot t$. The identity is stated over $\mathbb Z$, since the Bell matrices have integer entries.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.13, 'Occurrence reduction' ('For each ordered b ∈ B, attaching b to two variables of cRM_8 leaves, up to a known nonzero scalar and a fixed ordering of the six remaining variables, b^{⊗3}.'), p.F-67 (PDF p.85); Equation (F.43), p.F-64; Bell set B = {I, X, Y, Z}, Equation (F.11).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_9_13_rm8_occurrence_all_orientations :
    ∀ b : Bool → Bool → ℤ,
      (b = (fun u v => if u = v then 1 else 0) ∨
       b = (fun u v => if u = v then 0 else 1) ∨
       b = (fun u v => if u = v then 0 else if u then -1 else 1) ∨
       b = (fun u v => if u = v then (if u then -1 else 1) else 0)) →
    ∀ p q : Fin 8, p ≠ q → ∀ y : Fin 8 → Bool,
      (∑ u : Bool, ∑ v : Bool, b u v *
        (if ∃ a : Bool, ∃ w : Fin 8,
            Function.update (Function.update y p u) q v = fun t : Fin 8 =>
              a ^^ ((w.val.testBit 0 && t.val.testBit 0) ^^
                (w.val.testBit 1 && t.val.testBit 1) ^^ (w.val.testBit 2 && t.val.testBit 2))
          then 1 else 0)) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin 8 => t ≠ p ∧ t ≠ q ∧ t < t ^^^ (p ^^^ q)),
        (if p < q then b (y t) (y (t ^^^ (p ^^^ q))) else b (y (t ^^^ (p ^^^ q))) (y t)) := by sorry

end FullHolant.Supplement

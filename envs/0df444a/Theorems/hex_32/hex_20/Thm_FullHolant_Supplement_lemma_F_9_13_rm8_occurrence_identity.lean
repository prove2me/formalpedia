-- Prove2me | Theorems.hex_32.hex_20.Thm_FullHolant_Supplement_lemma_F_9_13_rm8_occurrence_identity
-- name    : FullHolant.Supplement.lemma_F_9_13_rm8_occurrence_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:49:35.490426+00:00
-- url     : https://prove2.me/theorems/3220404d-e30d-5dfd-a742-f85e76d54064
-- title:
--   Lemma F.9.13 (proof) — attaching a Bell signature $b$ to two variables of $\mathrm{RM}_8$ leaves $b^{\otimes3}$
-- statement:
--   Index the eight variables by the points $t\in\mathbb F_2^3$, numbered $0,\dots,7$ by their binary digits, and let
--   $$\mathrm{RM}_8(x)=\mathbf 1[x\in\mathrm{RM}(1,3)]\qquad(x\in\{0,1\}^8)$$
--   be the indicator of the first-order Reed–Muller code, that is, of the truth tables of the affine functions $\ell(t)=a+w\cdot t$ (Equation (F.43)). Let $b$ be one of the four ordered Bell signatures
--   $$I=\begin{pmatrix}1&0\\0&1\end{pmatrix},\quad X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad Y=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.$$
--   For variables $p<q$, put $h=p\oplus q$. Then for every assignment $y$ of the six remaining variables,
--   $$\sum_{u,v\in\{0,1\}}b(u,v)\,\mathrm{RM}_8\bigl(y,\ x_p=u,\ x_q=v\bigr)=\prod_{\substack{t\notin\{p,q\}\\ t<t\oplus h}}b\bigl(y_t,y_{t\oplus h}\bigr).$$
--
--   In words: attaching $b$, in the orientation $(p,q)$, to two variables of $\mathrm{RM}_8$ leaves exactly $b^{\otimes3}$ on the three translation pairs $\{t,t\oplus h\}$ of the remaining six variables, each pair oriented from its smaller to its larger index, with scalar $1$. This is the occurrence-reduction identity used in the proof of Lemma F.9.13 (from [SC20, full version, Lemma 8.9]). It lets three $b$-vertices be replaced by one $b$-vertex and one $c\,\mathrm{RM}_8$-vertex.
--
--   **Formalization Note.** Bits are Booleans, $\oplus$ on indices is bitwise xor on `Fin 8`, and code membership is the existence of $a\in\mathbb F_2$ and $w\in\mathbb F_2^3$ with $x_t=a+w\cdot t$ for all $t$. The Bell matrices have integer entries, so the identity is stated over $\mathbb Z$; it holds verbatim over $\mathbb C$. For the antisymmetric $Y$ the orientation matters: with $p>q$ the right side acquires the sign $-1$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.13, 'Occurrence reduction' ('For each ordered b ∈ B, attaching b to two variables of cRM_8 leaves, up to a known nonzero scalar and a fixed ordering of the six remaining variables, b^{⊗3}. This is the identity used in [SC20, full version, Lemma 8.9].'), p.F-67 (PDF p.85); RM_8(x) = 1[x ∈ RM(1,3)], Equation (F.43), p.F-64 (PDF p.82); Bell set B = {I, X, Y, Z} with the ordered matrices of Equation (F.11).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_9_13_rm8_occurrence_identity :
    ∀ b : Bool → Bool → ℤ,
      (b = (fun u v => if u = v then 1 else 0) ∨
       b = (fun u v => if u = v then 0 else 1) ∨
       b = (fun u v => if u = v then 0 else if u then -1 else 1) ∨
       b = (fun u v => if u = v then (if u then -1 else 1) else 0)) →
    ∀ p q : Fin 8, p < q → ∀ y : Fin 8 → Bool,
      (∑ u : Bool, ∑ v : Bool, b u v *
        (if ∃ a : Bool, ∃ w : Fin 8,
            Function.update (Function.update y p u) q v = fun t : Fin 8 =>
              a ^^ ((w.val.testBit 0 && t.val.testBit 0) ^^
                (w.val.testBit 1 && t.val.testBit 1) ^^ (w.val.testBit 2 && t.val.testBit 2))
          then 1 else 0)) =
      ∏ t ∈ Finset.univ.filter (fun t : Fin 8 => t ≠ p ∧ t ≠ q ∧ t < t ^^^ (p ^^^ q)),
        b (y t) (y (t ^^^ (p ^^^ q))) := by sorry

end FullHolant.Supplement

-- Prove2me | Theorems.hex_1d.hex_93.Thm_RecGaussColoring_Main_DN_regularize_spec
-- name    : RecGaussColoring.Main.DN.regularize_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:52.587823+00:00
-- url     : https://prove2.me/theorems/1d937e48-948a-5b90-953f-56d75b49408b
-- title:
--   Regularization yields a non-empty structure with degrees $(\delta_r,6\delta_r]$
-- statement:
--   Let $S,T$ be vertex sets with $|E(S,T)|>0$ and let $(S_r,T_r,\delta_r)=\mathrm{regularize}(S,T)$. Then $S_r\subseteq S$, $T_r\subseteq T$, both are non-empty, $\delta_r>0$, $\delta_r\ge\mathrm{avg}\,d_S(T)/8$, every $t\in T_r$ has $\delta_r<d_{S_r}(t)\le6\delta_r$, and every $s\in S_r$ has
--   $$d_{T_r}(s)\ \ge\ \frac{|E(S,T)|}{|S|\cdot 12\,(\log_{4/3}n+2)} .$$
--
--   This is KTY24 Lemma 10 ($\Delta_r\ge\mathrm{avg}\,d_T(S)/O(\log n)$, $\delta_r\ge\mathrm{avg}\,d_S(T)/8$) with the upper degree constant corrected to $6$.
-- source:
--   Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, arXiv:2406.00357 (2024), Algorithm 3 and Lemma 10; Kawarabayashi–Thorup, STACS 2014, Lemma 8 (constant corrected: $16/3\le 6$ instead of $5$)

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem regularize_spec (I : Graph3) (S T : Finset (Fin I.n)) (hST : 0 < edgeCount I S T) :
    (regularize I S T).1 ⊆ S ∧ (regularize I S T).2.1 ⊆ T ∧ (regularize I S T).1.Nonempty ∧
    (regularize I S T).2.1.Nonempty ∧ 0 < (regularize I S T).2.2 ∧
    avgDeg I S T / 8 ≤ (regularize I S T).2.2 ∧
    (∀ t ∈ (regularize I S T).2.1, (regularize I S T).2.2 < (deg I (regularize I S T).1 t : ℚ) ∧
      (deg I (regularize I S T).1 t : ℚ) ≤ 6 * (regularize I S T).2.2) ∧
    ∀ s ∈ (regularize I S T).1,
      (edgeCount I S T : ℝ) / ((S.card : ℝ) * (12 * (Real.logb (4 / 3) (I.n : ℝ) + 2))) ≤
        (deg I (regularize I S T).2.1 s : ℝ) := by sorry

end RecGaussColoring.Main.DN

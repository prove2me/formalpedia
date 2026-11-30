-- Prove2me | Theorems.hex_37.hex_98.Thm_FullHolant_Supplement_eq_F_17_kernels
-- name    : FullHolant.Supplement.eq_F_17_kernels
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:30:05.488311+00:00
-- url     : https://prove2.me/theorems/379812b2-32c2-56dc-9a12-6f6bf954c10d
-- title:
--   Equation (F.17) — Walsh contraction kernels and the input-swap action $T \mapsto ZT^{\mathsf T}Z$
-- statement:
--   Let $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$, $Z = \operatorname{diag}(1,-1)$, $D(s) = \operatorname{diag}(1, s)$, and $P = \begin{pmatrix}1&1\\1&-1\end{pmatrix}$ with $P^{-1} = \tfrac12 P$. For a $2\times 2$ matrix $M$ write $M^{\#} = XM^{\mathsf T}X$, the effect of swapping the two inputs of a transfer.
--
--   1. $ZP = PX$, i.e. $P^{-1}ZP = X$.
--   2. For every $T$,
--   $$P^{-1}\,(PTP^{-1})^{\#}\,P = Z\,T^{\mathsf T} Z .$$
--   3. For $s \ne 0$, the swap map fixes the rotation forms and rescales the reflection forms:
--   $$Z\,D(s)^{\mathsf T}Z = D(s), \qquad Z\,(XD(s))^{\mathsf T}Z = -s\,X\,D(s^{-1}).$$
--   4. The reflection kernel is $K^-(s) = D(-s)X = \begin{pmatrix}0&1\\-s&0\end{pmatrix}$, while the phase kernel is $K^+(s) = D(-s)$.
--
--   Thus the swap of inputs preserves the projective rotation classes $[D(s)]$ and reflection classes $[XD(s)]$ in Walsh coordinates. So the two kernels $K^{\pm}(s)$ of (F.17), together with their transposes, list every oriented contraction kernel needed in the odd cyclic and dihedral analysis.
--
--   **Formalization Note.** Matrices are explicit $2\times2$ complex matrices, $P^{-1}$ is written as $\tfrac12P$, and item 2 is stated for a generic matrix $\begin{pmatrix}a&b\\c&d\end{pmatrix}$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.6.4.1 ('The Walsh forms are P⁻¹R(s)P = D(s), P⁻¹ZP = X ... K+(s) = D(−s), K−(s) = D(−s)X = (0 1; −s 0) (F.17) ... In Walsh coordinates, swapping the two inputs acts on a transfer matrix T by P⁻¹(PTP⁻¹)#P = ZTᵀZ. This map fixes D(s) and sends XD(s) to −sXD(s⁻¹)'), pp.F-36–F-37 (PDF pp.54–55).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem eq_F_17_kernels
    (s : ℂ) (hs : s ≠ 0) :
    !![1, 0; 0, -1] * !![1, 1; 1, -1] = !![1, 1; 1, -1] * !![0, 1; 1, 0] ∧
    (∀ a b c d : ℂ,
      ((1 / 2 : ℂ) • !![1, 1; 1, -1]) *
          (!![0, 1; 1, 0] * (!![1, 1; 1, -1] * !![a, b; c, d] * ((1 / 2 : ℂ) • !![1, 1; 1, -1])).transpose *
            !![0, 1; 1, 0]) * !![1, 1; 1, -1] =
        !![1, 0; 0, -1] * (!![a, b; c, d]).transpose * !![1, 0; 0, -1]) ∧
    !![1, 0; 0, -1] * (!![1, 0; 0, s]).transpose * !![1, 0; 0, -1] = !![1, 0; 0, s] ∧
    !![1, 0; 0, -1] * (!![0, 1; 1, 0] * !![1, 0; 0, s]).transpose * !![1, 0; 0, -1] =
      (-s) • (!![0, 1; 1, 0] * !![1, 0; 0, s⁻¹]) ∧
    !![1, 0; 0, -s] * !![0, 1; 1, 0] = !![0, 1; -s, 0] := by sorry

end FullHolant.Supplement

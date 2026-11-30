-- Prove2me | Theorems.hex_0d.hex_1e.Thm_NullConeTwoSource_two_copy_determinant
-- name    : NullConeTwoSource.two_copy_determinant
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:02:01.578837+00:00
-- url     : https://prove2.me/theorems/0d1ef6ea-ddf1-481d-bc4b-c54035de4958
-- title:
--   Weighted two-copy Gram determinant identity
-- statement:
--   Let $S$ be a finite set, $p_i$ real weights, and $a_i,b_i$ complex amplitudes. Write $A=\sum_{i\in S}p_i|a_i|^2$, $B=\sum_{i\in S}p_i|b_i|^2$, and $C=\sum_{i\in S}p_i a_i\overline{b_i}$. Then
--
--   $$
--   \sum_{i,j\in S}p_ip_j\,|a_i b_j-b_i a_j|^2=2\bigl(AB-(\operatorname{Re}C)^2-(\operatorname{Im}C)^2\bigr).
--   $$
--
--   This finite quadrature identity evaluates the two-source Gram determinant with both components of the complex mixed overlap.
-- source:
--   Original Prove2Me two-source trial motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Appendix D.3, Eq. (D.48), https://arxiv.org/html/2611.34924v1#A4.E48.

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped ComplexConjugate

theorem NullConeTwoSource.two_copy_determinant {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) (a b : ι → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * ‖a i*b j-b i*a j‖^2) =
    2*((∑ i ∈ s, p i*‖a i‖^2)*(∑ i ∈ s, p i*‖b i‖^2) -
      ((∑ i ∈ s, p i*(a i*conj (b i)).re)^2 +
       (∑ i ∈ s, p i*(a i*conj (b i)).im)^2)) := by sorry

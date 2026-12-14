-- Prove2me | Theorems.hex_05.hex_ef.Thm_LocalLindbladLearn_lemma_3_8
-- name    : LocalLindbladLearn.lemma_3_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:20.965878+00:00
-- url     : https://prove2.me/theorems/05eff244-e3db-5166-a8a4-c0edf44a8bdc
-- title:
--   Coefficient recovery from the $\chi$-matrix
-- statement:
--   Let $\mathcal L$ be a $k$-local Lindbladian on $n$ qubits and let $\chi$ be its $\chi$-matrix, $\mathcal L(A)=\sum_{b,c}\chi_{bc}P_bAP_c$. Then
--   $$h_a=\frac i2\big(\chi_{a0}-\chi_{0a}\big)\quad\text{for all }a\in\mathcal P_{n,k},\qquad \gamma_{bc}=\chi_{bc}\quad\text{for all }(b,c)\in\Gamma_k .$$
--
--   This identifies the physical coefficients with entries of the $\chi$-matrix, which Eq. (22) relates to the PTM generator.
--
--   Differences from the source: none.
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Lemma 3.8, p. 27 (PDF 29)

import Mathlib
import Definitions.hex_67.hex_13.Def_LocalLindbladLearn_ChiMatrix
import Definitions.hex_f4.hex_8e.Def_ArbLindbladLearn_gen
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

namespace LocalLindbladLearn

/-- Lemma 3.8 (Coefficient recovery from `χ`-matrix, p. 27, PDF 29), arXiv:2606.20535v3: for a
`k`-local Lindbladian, `h_a = (i/2)(χ_{a0} − χ_{0a})` for every `a ∈ 𝒫_{n,k}` and `γ_bc = χ_bc`
for every `(b, c) ∈ Γ_k`. -/
theorem lemma_3_8 {n : ℕ} (k : ℕ) (c : Coeffs n) (hc : IsLindbladCoeffs c)
    (hloc : IsKLocal k c) :
    (∀ a ∈ Pnk n k, ((c.h a : ℝ) : ℂ) = Complex.I / 2 * (chiCoeff (gen c) a 0 - chiCoeff (gen c) 0 a)) ∧
      ∀ p ∈ Gammak n k, c.γ p.1 p.2 = chiCoeff (gen c) p.1 p.2 := by sorry

end LocalLindbladLearn

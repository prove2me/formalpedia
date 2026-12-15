-- Prove2me | Theorems.hex_3a.hex_ac.Thm_BoundInfo_eq_J_4_J_9
-- name    : BoundInfo.eq_J_4_J_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T04:21:42.264495+00:00
-- url     : https://prove2.me/theorems/3aac65f1-d618-5915-b1a3-5d7fa7da72d0
-- title:
--   Eqs. (J.4)-(J.11): a valid POVM and the $\alpha$-independent slices, the Appendix G member $t=\frac12-\frac{\sqrt{21}}{42}$, $\epsilon=\frac45$
-- statement:
--   For every $2\le\alpha\le4$: all entries of (J.4) are nonnegative and every column sums to one, so $\{E_z\}$ is a POVM; the law $P(x,y,z)=\mathrm{Tr}[(A_x\otimes B_y\otimes E_z)|\Psi_\alpha\rangle\langle\Psi_\alpha|]$ has the slices $M_0=\begin{pmatrix}11/210&1/42\\1/42&0\end{pmatrix}$, $M_1=\begin{pmatrix}0&1/42\\1/42&11/210\end{pmatrix}$, $M_\perp=\begin{pmatrix}22/105&4/21\\4/21&22/105\end{pmatrix}$, independently of $\alpha$ ((J.8)-(J.9)); this is the Appendix G member with $t=\frac12-\frac{\sqrt{21}}{42}$, $\delta=\frac12-\frac{\sqrt{21}}{22}$, $\epsilon=\frac45$ (J.10); and $2\delta=1-\frac{\sqrt{21}}{11}<\frac45<\frac{100}{121}=4\delta(1-\delta)$ (J.11).
--
--   Differences from the source:
--   - encoding: P(x, y, z) = Tr[(A_x ⊗ B_y ⊗ E_z)|Ψ_α⟩⟨Ψ_α|] → the real part of ⟨Ψ_α|(A_x ⊗ B_y ⊗ E_z)|Ψ_α⟩ (Kronecker products, flag index Fin 7 ordered Φ, 01, 12, 20, 10, 21, 02); reason: the trace of a rank-one projector product is this inner product, which is real here
--   - encoding: the third row of (J.4) is printed as 1 − (the two rows above) → adaptedProb α none k := 1 − q₀(k) − q₁(k), so the column sums are 1 by construction and the content of the first clause is nonnegativity; reason: the page defines the row this way (page image of (J.4))
--   - encoding: X, Y ∈ {0,1}, Z ∈ {0,1,⊥} → Fin 2, Fin 2, Option (Fin 2) with none = ⊥; reason: relabelling of the alphabets
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eqs. (J.4)-(J.9) (valid POVM and α-independent slices), p. 21

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_d2.hex_22.Def_BoundInfo_PauwelsTableI
import Definitions.hex_b9.hex_36.Def_BoundInfo_QuantumStates

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Eqs. (J.4)-(J.11), arXiv:2607.25838v2, pp. 21-22: for `2 ≤ α ≤ 4`, all entries of (J.4) are
nonnegative and each column sums to one (a valid POVM), and
`P(x, y, z) = Tr[(A_x ⊗ B_y ⊗ E_z)|Ψ_α⟩⟨Ψ_α|]` has the α-independent slices
`M₀ = [[11/210, 1/42], [1/42, 0]]`, `M₁ = [[0, 1/42], [1/42, 11/210]]`,
`M_⊥ = [[22/105, 4/21], [4/21, 22/105]]` (J.8)-(J.9); this is the member of the Appendix G family
with `t = 1/2 − √21/42`, `δ = 1/2 − √21/22`, `ϵ = 4/5` (J.10), and
`2δ = 1 − √21/11 < 4/5 < 100/121 = 4δ(1 − δ)` (J.11). -/
theorem eq_J_4_J_9 (α : ℝ) (h₂ : 2 ≤ α) (h₄ : α ≤ 4) :
    (∀ z k, 0 ≤ adaptedProb α z k) ∧ (∀ k, ∑ z, adaptedProb α z k = 1) ∧
    (∀ x y : Fin 2, adaptedLaw α (x, y, some 0) =
      (!![11 / 210, 1 / 42; 1 / 42, 0] : Matrix (Fin 2) (Fin 2) ℝ) x y) ∧
    (∀ x y : Fin 2, adaptedLaw α (x, y, some 1) =
      (!![0, 1 / 42; 1 / 42, 11 / 210] : Matrix (Fin 2) (Fin 2) ℝ) x y) ∧
    (∀ x y : Fin 2, adaptedLaw α (x, y, none) =
      (!![22 / 105, 4 / 21; 4 / 21, 22 / 105] : Matrix (Fin 2) (Fin 2) ℝ) x y) ∧
    adaptedLaw α = gSource (1 / 2 - Real.sqrt 21 / 42) (4 / 5) ∧
    gDelta (1 / 2 - Real.sqrt 21 / 42) = 1 / 2 - Real.sqrt 21 / 22 ∧
    2 * gDelta (1 / 2 - Real.sqrt 21 / 42) = 1 - Real.sqrt 21 / 11 ∧
    1 - Real.sqrt 21 / 11 < 4 / 5 ∧ (4 / 5 : ℝ) < 100 / 121 ∧
    4 * gDelta (1 / 2 - Real.sqrt 21 / 42) * (1 - gDelta (1 / 2 - Real.sqrt 21 / 42)) =
      100 / 121 := by sorry

end BoundInfo

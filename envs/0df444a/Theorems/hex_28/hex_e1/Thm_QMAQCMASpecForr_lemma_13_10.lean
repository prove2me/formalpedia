-- Prove2me | Theorems.hex_28.hex_e1.Thm_QMAQCMASpecForr_lemma_13_10
-- name    : QMAQCMASpecForr.lemma_13_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:55:33.24278+00:00
-- url     : https://prove2.me/theorems/28e1ce3a-48bd-5341-b8a1-d28be16feea9
-- title:
--   Lemma 13.10 (p. 82): a single sandwiched query preserves quasi-evenness
-- statement:
--   For all $o$, $R\le\ell^{1/10}/2$, $1\le d\le R$ and operators $A$ on the register $A$ with $\|A\|_{op}\le1$: $\big\|\mathrm{QE}_{\ge o+d}\big(\sum_yA|y\rangle\langle y|\otimes(\tilde X_{U_y}\otimes e_1(\mathrm{Con}_R\tilde G^2_y\mathrm{Con}_R)+\tilde Z_{U_y}\otimes e_0(\mathrm{Con}_R\tilde G^2_y\mathrm{Con}_R))\big)\mathrm{QE}_o\big\|_{op}\le\big(\frac{2^{14}R^5d}{\sqrt\ell}\big)^{d/4}$ (215), $\mathrm{id}_A$ omitted on the projectors.
--
--   Differences from the source:
--   - encoding: the register A with |y><y| → {0,1}^n x W (query string and a finite workspace); reason: the register on which A and |y><y| act
--   - encoding: functions of a Hermitian operator (diagonalize and apply f) → continuous functional calculus (cfc) / matrix exponential; reason: the same operator for Hermitian matrices
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
-- source:
--   arXiv:2511.09551v2, Lemma 13.10, p. 82

import Mathlib
import Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 13.10 (Single query preserves quasi-evenness)** (arXiv:2511.09551v2, p. 82). For all
`o`, `R ≤ ℓ^{1/10}/2`, `1 ≤ d ≤ R` and operators `A` on the register `A` with `‖A‖_op ≤ 1`,
`‖QE_{≥o+d}(∑_y A·|y⟩⟨y| ⊗ (X̃_{U_y} ⊗ e₁(Con_R G̃²_y Con_R) + Z̃_{U_y} ⊗ e₀(Con_R G̃²_y Con_R)))
QE_o‖_op ≤ (2^{14}R⁵d/√ℓ)^{d/4}` (215), with `id_A` omitted on the projectors. -/
theorem lemma_13_10 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (W : Type) [Fintype W] [DecidableEq W]
    (A : Matrix (Cube n × W) (Cube n × W) ℂ) (hA : opNorm A ≤ 1) (o R d : ℕ)
    (hR : (R : ℝ) ≤ (ℓ : ℝ) ^ ((1 : ℝ) / 10) / 2) (hd1 : 1 ≤ d) (hdR : d ≤ R) :
    opNorm (onUS (QEge (ℓ := ℓ) (o + d)) * query1310 A (R : ℝ) * onUS (QE (o : ℝ))) ≤
      ((2 : ℝ) ^ 14 * (R : ℝ) ^ 5 * d / Real.sqrt ℓ) ^ ((d : ℝ) / 4) := by sorry

end QMAQCMASpecForr

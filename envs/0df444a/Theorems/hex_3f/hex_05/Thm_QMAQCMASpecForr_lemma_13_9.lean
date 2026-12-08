-- Prove2me | Theorems.hex_3f.hex_05.Thm_QMAQCMASpecForr_lemma_13_9
-- name    : QMAQCMASpecForr.lemma_13_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:55:18.954528+00:00
-- url     : https://prove2.me/theorems/3f0534c0-e932-571b-8b7c-8900056ffdcf
-- title:
--   Lemma 13.9 (p. 80): √(1 − ½exp(−κ Con_R G̃²_y Con_R)) rarely increases the number of odd modes by d
-- statement:
--   For $y\ne0^n$, $0\le\kappa\le1$, $R\le\ell^{1/10}/2$ and $1\le d\le R$: $\big\|\sum_o\mathrm{QE}_{\ge o+d}\sqrt{1-\frac12\exp(-\kappa\,\mathrm{Con}_R\tilde G^2_y\mathrm{Con}_R)}\,\mathrm{QE}_o\big\|_{op}\le(64R^5/\sqrt\ell)^{d/4}$ (209), the sum over all $o\ge0$.
--
--   Differences from the source:
--   - reading: kappa <= 1 → 0 <= kappa <= 1; reason: kappa is the positive constant 1/10
--   - encoding: sum over all o → sum over o = 0, …, 2^n; reason: for o + d > 2^n - 1 (the largest number of odd modes x != 0) QE_{>=o+d} = 0
--   - encoding: sqrt(1 - (1/2) exp(-kappa X)) for Hermitian X → cfc of t -> sqrt(1 - (1/2)e^{-kappa t}) at X; reason: the same operator
--   - encoding: l-boson space with the position Fock basis of (45) and momentum operators defined by (48) → C^{Fock n l} with coordinates the momentum Fock basis, momentum ladder operators acting as in (45), position operators by inverting (48); reason: Section 8.3: the momentum Fock basis is the exact analog of the position one; the Hadamard relation (48) holds in both descriptions, so the operators coincide
-- source:
--   arXiv:2511.09551v2, Lemma 13.9, p. 80

import Mathlib
import Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Lemma 13.9** (arXiv:2511.09551v2, p. 80). For `y ≠ 0^n`, `0 ≤ κ ≤ 1`, `R ≤ ℓ^{1/10}/2` and
`1 ≤ d ≤ R`, `‖∑_o QE_{≥o+d} · √(1 − ½exp(−κ(Con_R · G̃²_y · Con_R))) · QE_o‖_op ≤
(64R⁵/√ℓ)^{d/4}` (209), the sum over all `o ≥ 0`. -/
theorem lemma_13_9 (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (y : Cube n) (hy : y ≠ zeroC n)
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (R : ℕ) (hR : (R : ℝ) ≤ (ℓ : ℝ) ^ ((1 : ℝ) / 10) / 2)
    (d : ℕ) (hd1 : 1 ≤ d) (hdR : d ≤ R) :
    opNorm (∑ o ∈ Finset.range (2 ^ n + 1),
        QEge (ℓ := ℓ) (o + d) *
          cfc (fun t : ℝ => Real.sqrt (1 - (1 / 2) * Real.exp (-κ * t)))
            (Con (R : ℝ) * Gt2 y * Con (R : ℝ)) * QE (o : ℝ)) ≤
      (64 * (R : ℝ) ^ 5 / Real.sqrt ℓ) ^ ((d : ℝ) / 4) := by sorry

end QMAQCMASpecForr

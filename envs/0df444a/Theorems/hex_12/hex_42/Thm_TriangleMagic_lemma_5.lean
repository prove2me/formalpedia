-- Prove2me | Theorems.hex_12.hex_42.Thm_TriangleMagic_lemma_5
-- name    : TriangleMagic.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:19.091231+00:00
-- url     : https://prove2.me/theorems/1242c3ea-f6ca-51bc-b7c3-34ef57ac6dfb
-- title:
--   Lemma 5: if the minimal magic purity is $1/(d-1/2)$, every nonzero magic witness has $\mathrm{Tr}W/\sqrt{\mathrm{Tr}W^2}\ge1/\sqrt2$
-- statement:
--   **Lemma 5.** Let $n\ge1$, $d=2^n$, and suppose the minimal purity of $n$-qubit magic states is $1/(d-1/2)$, i.e. $r_n=1/(d-1/2)$. Then every nonzero magic witness $W$ (Hermitian, $\mathrm{Tr}(W\sigma)\ge0$ for every stabilizer state $\sigma$) satisfies $\mathrm{Tr}(W)/\sqrt{\mathrm{Tr}(W^2)}\ge1/\sqrt2$.
--
--   Differences from the source:
--   - reading: "If the minimal purity of magic states is arbitrarily close to $1/(d-1/2)$" → $r_n=1/(2^n-1/2)$ at the qubit number $n$ of $W$; reason: the infimum $r_n$ of magic purities equal to $1/(d-1/2)$ is "arbitrarily close"; only the dimension of $W$ is used in the proof
--   - encoding: the minimal value of $\mathrm{Tr}(W)/\sqrt{\mathrm{Tr}(W^2)}$ over valid witnesses → the bound for every witness $W\ne0$; reason: $W\ne0$ excludes the undefined $0/0$; under the hypothesis a witness with $\mathrm{Tr}W=0$ is $0$
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Lemma 5, p. 16

import Mathlib
import Definitions.hex_e1.hex_21.Def_TriangleMagic_Witness

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Lemma 5** (arXiv:2512.16777v2, p. 16). If the minimal purity of `n`-qubit magic states is
`1/(d − 1/2)` (`d = 2ⁿ`), every nonzero magic witness `W` satisfies
`Tr(W)/√Tr(W²) ≥ 1/√2`. -/
theorem lemma_5 (n : ℕ) (hn : 1 ≤ n) (hr : minMagicPurity n = 1 / ((2 : ℝ) ^ n - 1 / 2))
    (W : Mat n) (hW : IsMagicWitness W) (hW0 : W ≠ 0) :
    1 / Real.sqrt 2 ≤ W.trace.re / Real.sqrt (purity W) := by sorry

end TriangleMagic

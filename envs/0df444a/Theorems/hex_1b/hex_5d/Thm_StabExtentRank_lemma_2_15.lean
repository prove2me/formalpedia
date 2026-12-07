-- Prove2me | Theorems.hex_1b.hex_5d.Thm_StabExtentRank_lemma_2_15
-- name    : StabExtentRank.lemma_2_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:03.511511+00:00
-- url     : https://prove2.me/theorems/1b5d7e1f-fa4f-5fe6-89b8-42d84385a12a
-- title:
--   Lemma 2.15 — elementary function-norm inequalities
-- statement:
--   For $f,g:\mathbb F_2^n\to\mathbb C$, with the normalized inner product and norms of Section 2.4,
--   $$|\langle f,g\rangle|\le\|f\|_2\|g\|_2,\qquad2^{-n}\|f\|_\infty^2\le\|f\|_2^2\le\|f\|_\infty^2,$$
--   and more precisely
--   $$\|f\|_2^2\le\frac{|\operatorname{supp}(f)|}{2^n}\|f\|_\infty^2.\tag{2.8}$$
--
--   Inequality (2.8) turns the stable-rank bound into the support bound of Corollary 5.4.
--
--   Differences from the source: none.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 2.15, p. 10

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_d7.hex_55.Def_StabExtentRank_Functions

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 2.15 (Elementary function-norm inequalities; arXiv:2610.06819v1, p. 10). For
`f, g : 𝔽₂^n → ℂ` with the normalized norms of Section 2.4: `|⟨f, g⟩| ≤ ‖f‖₂ ‖g‖₂`,
`2^{-n} ‖f‖_∞² ≤ ‖f‖₂² ≤ ‖f‖_∞²`, and `‖f‖₂² ≤ (|supp f| / 2^n) ‖f‖_∞²` (eq. (2.8)). -/
theorem lemma_2_15 (n : ℕ) (f g : (Fin n → ZMod 2) → ℂ) :
    ‖fnInner f g‖ ≤ fnNorm2 f * fnNorm2 g ∧
    ((2 : ℝ) ^ n)⁻¹ * fnNormInf f ^ 2 ≤ fnNorm2 f ^ 2 ∧
    fnNorm2 f ^ 2 ≤ fnNormInf f ^ 2 ∧
    fnNorm2 f ^ 2 ≤ ((fnSupp f).card / (2 : ℝ) ^ n) * fnNormInf f ^ 2 := by sorry

end StabExtentRank

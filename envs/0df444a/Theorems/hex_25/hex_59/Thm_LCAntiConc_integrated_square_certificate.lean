-- Prove2me | Theorems.hex_25.hex_59.Thm_LCAntiConc_integrated_square_certificate
-- name    : LCAntiConc.integrated_square_certificate
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T11:30:02.40547+00:00
-- url     : https://prove2.me/theorems/25598058-932c-5c90-aff0-6c21b04bb2ff
-- title:
--   Coefficientwise integration of polynomial squares
-- statement:
--   Fix finitely many real polynomials $g_1,\ldots,g_N$ of degree at most $D$. Let $c_i(\omega)$ be real coefficients on a measure space, and assume that every product $c_i c_j$ is integrable. Then the random polynomial
--   $$
--   \left(\sum_i c_i(\omega)g_i\right)^2
--   $$
--   has integrable coefficients. Its coefficientwise integral is a sum of $N$ squares, each of degree at most $2D$.
--
--   The statement makes explicit a finite-span case of taking expectations of polynomial squares, as used for the strengthened anti-concentration estimates in the source. Formalization by Alexander Richard Towell with substantial OpenAI Codex assistance.
-- source:
--   Stefan Tiegel, Dimension-Independent Anti-Concentration Certificates for Log-Concave Distributions, STOC 2027 submission #1470, Definition 4.1 and proof of Lemma 4.13, manuscript pp. 17 and 30 (PDF pp. 19 and 32). This is an explicit finite-Gram formulation of the step of taking expectations of squares, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1470.pdf#page=32.

import Mathlib
import Definitions.hex_3a.hex_8b.Def_LCAntiConc_polyExpect
import Definitions.hex_df.hex_d6.Def_LCAntiConc_PolyIntegrable

namespace LCAntiConc

open MeasureTheory MvPolynomial

theorem integrated_square_certificate {Ω σ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {N D : ℕ} (c : Ω → Fin N → ℝ) (g : Fin N → MvPolynomial σ ℝ)
    (hc : ∀ i j, Integrable (fun ω => c ω i * c ω j) μ)
    (hg : ∀ i, (g i).totalDegree ≤ D) :
    PolyIntegrable μ (fun ω => (∑ i, MvPolynomial.C (c ω i) * g i) ^ 2) ∧
    ∃ r : Fin N → MvPolynomial σ ℝ,
      polyExpect μ (fun ω => (∑ i, MvPolynomial.C (c ω i) * g i) ^ 2) = ∑ i, (r i) ^ 2 ∧
      (∀ i, (r i ^ 2).totalDegree ≤ 2 * D) := by sorry

end LCAntiConc

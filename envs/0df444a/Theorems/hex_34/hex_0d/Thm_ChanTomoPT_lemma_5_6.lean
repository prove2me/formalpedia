-- Prove2me | Theorems.hex_34.hex_0d.Thm_ChanTomoPT_lemma_5_6
-- name    : ChanTomoPT.lemma_5_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:54:35.995398+00:00
-- url     : https://prove2.me/theorems/340dcaa5-c243-59c0-9ebf-0c20f64d07e3
-- title:
--   Lemma 5.6 — √(2/d1)-Lipschitz, E tr|F|² ≥ κ/(2r), E tr|F|⁴ ≤ 256/r³ (Section 5.2)
-- statement:
--   For $U_x,U_y\in\mathbb U_{r-\eta}$ let $F(U_x,U_y)=\frac1{d_1}\operatorname{tr}_{anc}(|\hat V_0\rangle\!\rangle(\langle\!\langle U_x\Delta|-\langle\!\langle U_y\Delta|))$. Then $f=\|F\|_1$ is $\sqrt{2/d_1}$-Lipschitz with respect to the $\ell_2$-sum of the Frobenius norms, and for independent Haar-random $U_x,U_y$: $\mathbb E[\operatorname{tr}|F|^2]\ge\kappa/(2r)$ and $\mathbb E[\operatorname{tr}|F|^4]\le256/r^3$.
--
--   Differences from the source:
--   - reading: the Section 5.2 construction with its standing assumptions → d2 ≥ 2, d1 < r d2 < d1 + r, 2r ≤ d1 d2 (55), ε ∈ (0, 1/2); reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - reading: stated inside a theorem proof without hypotheses → ε ≤ κ^{3/2}/9200 (Theorem 5.4); reason: a lemma stated inside a proof inherits that theorem's hypotheses
--   - encoding: Lipschitz with respect to the ℓ2-sum of Frobenius norms → PairLipschitz L f; reason: definition written out on unitary pairs
--   - encoding: E[tr|F|⁴] ≤ bound → integrability of the fourth moment plus the Bochner integral bound; reason: excludes the junk value 0 of a non-integrable Bochner integral (trap 2)
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 5.6, p. 47

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_e4.hex_b9.Def_ChanTomoPT_Sec52
import Definitions.hex_32.hex_28.Def_ChanTomoPT_HaarPair

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 5.6** (arXiv:2604.17369v2, Lemma 5.6, p. 47; inside the proof of Lemma 5.5, carrying
Theorem 5.4's `ε ≤ κ^{3/2}/9200`). For `U_x, U_y ∈ U_{r−η}` let
`F(U_x, U_y) = (1/d1) tr_anc(|V̂₀⟩⟩(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))`, `V̂₀ = V₀ + V₀′` (`F56`). Then
`f = ‖F‖₁ = tr|F|` is `√(2/d1)`-Lipschitz with respect to the `ℓ₂`-sum of the Frobenius norms, and
for independent Haar-random `U_x, U_y ∼ U_{r−η}`, `E[tr(|F|²)] ≥ κ/(2r)` and
`E[tr(|F|⁴)] ≤ 256/r³` (the fourth moment is integrable).

The §5.2 regime (`d2 > 1`, `d1 < r d2 < d1 + r`), the standing assumption (55) `r ≤ d1 d2 / 2` and `ε ∈ (0, 1/2)` (§5.2.1) are hypotheses; `κ = (r d2 − d1)/d1`, `η = d1 − r⌊d1/r⌋`. -/
theorem lemma_5_6 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hr : 0 < r) (hd2 : 2 ≤ d2) (hlo : d1 < r * d2)
    (hhi : r * d2 < d1 + r) (h55 : 2 * r ≤ d1 * d2) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hε : ε ≤ kappa d1 d2 r ^ (3 / 2 : ℝ) / 9200) :
    PairLipschitz (Real.sqrt (2 / d1)) (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ =>
        WildeQIT.traceNorm (F56 d1 d2 r ε Ux Uy)) ∧
      kappa d1 d2 r / (2 * r) ≤ haarPairExp (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ => trAbsSq (F56 d1 d2 r ε Ux Uy)) ∧
      HaarPairIntegrable (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ => trAbsFourth (F56 d1 d2 r ε Ux Uy)) ∧
      haarPairExp (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ => trAbsFourth (F56 d1 d2 r ε Ux Uy)) ≤ 256 / (r : ℝ) ^ 3 := by sorry

end ChanTomoPT

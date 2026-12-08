-- Prove2me | Theorems.hex_14.hex_ef.Thm_ChanTomoPT_lemma_5_3
-- name    : ChanTomoPT.lemma_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:52:11.157105+00:00
-- url     : https://prove2.me/theorems/14ef3eed-6ae1-5d38-8f1d-397011bc15a4
-- title:
--   Lemma 5.3 — the Choi distance of E_{U_x}, E_{U_y} is ε√(32/d1)-Lipschitz with mean ≥ ε/19830
-- statement:
--   Suppose $\varepsilon\le1/39660$. For $U\in\mathbb U_{d_1'}$ let $\mathcal E_U=\operatorname{tr}_{anc}(V_{\varepsilon,U}(\cdot)V_{\varepsilon,U}^\dagger)$ (Eq. (58)). Then $f(U_x,U_y)=\frac1{d_1}\|C_{\mathcal E_{U_x}}-C_{\mathcal E_{U_y}}\|_1$ is $\varepsilon\sqrt{32/d_1}$-Lipschitz with respect to the $\ell_2$-sum of the Frobenius norms, and $\mathbb E[f(U_x,U_y)]\ge\varepsilon/19830$ for independent Haar-random $U_x,U_y$.
--
--   Differences from the source:
--   - reading: the Section 5.1 construction with its standing assumptions → d1 ≤ r d2, 3 r d2 ≤ 4 d1, 2r ≤ d1 d2 (55), ε > 0; reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - reading: for all U_x, U′_x, U_y, U′_y ∈ U_{d′} → U_{d1′}; reason: the lemma's own domain U_{d1′}; d′ is a typo-level slip of notation
--   - encoding: Lipschitz with respect to the ℓ2-sum of Frobenius norms → PairLipschitz L f; reason: definition written out on unitary pairs
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 5.3, p. 39

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_b6.hex_65.Def_ChanTomoPT_Sec51
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation
import Definitions.hex_32.hex_28.Def_ChanTomoPT_HaarPair

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 5.3** (arXiv:2604.17369v2, Lemma 5.3, p. 39). Suppose `ε ≤ 1/39660`. For `U ∈ U_{d1′}`
let `E_U = tr_anc(V_{ε,U}(·)V_{ε,U}†)` with `V_{ε,U}` of Eq. (58). Then
`f(U_x, U_y) = (1/d1) ‖C_{E_{U_x}} − C_{E_{U_y}}‖₁` is `ε √(32/d1)`-Lipschitz with respect to the
`ℓ₂`-sum of the Frobenius norms, for all `U_x, U′_x, U_y, U′_y ∈ U_{d1′}`, and for independent
Haar-random `U_x, U_y ∼ U_{d1′}`, `E[f(U_x, U_y)] ≥ ε / 19830`.

The §5.1 regime `d1 ≤ r d2 ≤ (4/3) d1`, the standing assumption (55) `r ≤ d1 d2 / 2` and positive dimensions are hypotheses; the Type I construction (Eq. (58)) uses `ε ∈ (0, 1/2)`. -/
theorem lemma_5_3 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hr : 0 < r) (hlo : d1 ≤ r * d2)
    (hhi : 3 * (r * d2) ≤ 4 * d1) (h55 : 2 * r ≤ d1 * d2) (ε : ℝ) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 39660) :
    PairLipschitz (ε * Real.sqrt (32 / d1)) (fun Ux Uy : Matrix.unitaryGroup (Fin (dPrime d1)) ℂ =>
        choiDist (contract (V51 d1 d2 r ε Ux)) (contract (V51 d1 d2 r ε Uy))) ∧
      ε / 19830 ≤ haarPairExp (fun Ux Uy : Matrix.unitaryGroup (Fin (dPrime d1)) ℂ =>
        choiDist (contract (V51 d1 d2 r ε Ux)) (contract (V51 d1 d2 r ε Uy))) := by sorry

end ChanTomoPT

-- Prove2me | Theorems.hex_42.hex_a3.Thm_CoupledMinMaxHardness_lemma_D_5
-- name    : CoupledMinMaxHardness.lemma_D_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:24.229542+00:00
-- url     : https://prove2.me/theorems/42a32df0-18dc-5478-a213-5f2ea4609adf
-- title:
--   Lemma D.5 (corrected: b : [0,1]^d → ℝ^n) — for β > 0 the relaxed correspondence Q^β is (2L√d/β)-Lipschitz in the Hausdorff metric
-- statement:
--   Let $F,A,b$ be QuasiVI data satisfying the promise of Problem 8 ($F$ $G$-Lipschitz, $A$ and $b$ $L$-Lipschitz, $Q(z)\neq\emptyset$ on the cube). For every $\beta>0$ the correspondence $Q^\beta:[0,1]^d\rightrightarrows[0,1]^d$ is $\frac{2L\sqrt d}{\beta}$-Lipschitz in the Euclidean Hausdorff metric: $d_H(Q^\beta(z),Q^\beta(z'))\le\frac{2L\sqrt d}{\beta}\|z-z'\|$ for all $z,z'\in[0,1]^d$.
--
--   Differences from the source:
--   - correction: Problems 8-9: b : R^n → R^d and Q^ν(z̃) = {z : A(z̃)z ≤ b(z̃) + ν1_d} → b : [0,1]^d → R^n and ν1 with 1 ∈ R^n; reason: the printed types are inconsistent with A(z̃)z ∈ R^n; the proofs of Proposition B.2 (p. 34) and Lemma D.4 (p. 36) use b : [0,1]^d → R^n; only ill-typed data are excluded
-- source:
--   arXiv:2411.03248v3, Lemma D.5, p. 37

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_54.hex_30.Def_CoupledMinMaxHardness_Hausdorff
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Lemma D.5** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma D.5,
p. 37). "For any β > 0, the correspondence Q^β : [0, 1]^d → 2^{[0,1]^d} is 2L√d/β-Lipschitz in the
Hausdorff metric."

**Formalization Note** The data of a QuasiVI instance (Problem 8: `F` `G`-Lipschitz, `A`, `b`
`L`-Lipschitz, `Q(z) ≠ ∅` on the cube); Hausdorff-Lipschitz is Definition D.1 with the Euclidean
distance, on the domain `[0,1]^d`. -/
theorem lemma_D_5 {d n : ℕ} (P : QVIFun d n) (G L : ℝ) (hP : P.Promise G L) (β : ℝ)
    (hβ : 0 < β) :
    HausdorffLipschitzOn (P.Q β) (2 * L * Real.sqrt d / β) (cube d) := by sorry

end CoupledMinMaxHardness

-- Prove2me | Theorems.hex_11.hex_b6.Thm_CoupledMinMaxHardness_lemma_D_6
-- name    : CoupledMinMaxHardness.lemma_D_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:12.377551+00:00
-- url     : https://prove2.me/theorems/11b6c86c-2578-506a-a599-317cd225b19e
-- title:
--   Lemma D.6 (corrected: ∥F(z)∥ ≤ √d on the cube) — min over Q^ν(z) of F(z)ᵀz′ exceeds the min over Q^{ν+β}(z) by at most dβ/ν
-- statement:
--   Let $F,A,b$ be QuasiVI data satisfying the promise of Problem 8. For every $z\in[0,1]^d$ with $\|F(z)\|\le\sqrt d$, every $\nu>0$ and $\beta>0$: $\min_{z'\in Q^\nu(z)}F(z)^\top z'\le\min_{z'\in Q^{\nu+\beta}(z)}F(z)^\top z'+\frac{d\beta}{\nu}$.
--
--   Differences from the source:
--   - correction: no bound on F beyond Lipschitz continuity (Problem 8) → added premise ∥F(z)∥ ≤ √d at the given point z; reason: the printed lemma is false under Problem 8: d = n = 1, A ≡ 1, b ≡ 0, F ≡ −M, ν = β = 1/2 give −M/2 ≤ −M + 1, false for M > 2 (DISPROOF.md); the proof (p. 37) uses exactly ∥F(z)∥ ≤ √d at this z; excluded: points z with ∥F(z)∥ > √d
--   - encoding: min over Q^ν(z) → sInf of the values over Q^ν(z); reason: the set is nonempty and compact, so the infimum is the minimum
--   - correction: Problems 8-9: b : R^n → R^d and Q^ν(z̃) = {z : A(z̃)z ≤ b(z̃) + ν1_d} → b : [0,1]^d → R^n and ν1 with 1 ∈ R^n; reason: the printed types are inconsistent with A(z̃)z ∈ R^n; the proofs of Proposition B.2 (p. 34) and Lemma D.4 (p. 36) use b : [0,1]^d → R^n; only ill-typed data are excluded
-- source:
--   arXiv:2411.03248v3, Lemma D.6, p. 37

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Lemma D.6** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma D.6,
p. 37), with the operator bound used by its proof. "Given z, ν > 0, and β > 0, it holds
min_{z′∈Q^ν(z)} F(z)ᵀz′ ≤ min_{z′∈Q^{ν+β}(z)} F(z)ᵀz′ + dβ/ν."

**Formalization Note** The data of a QuasiVI instance (Problem 8) with `z ∈ [0,1]^d`, and the bound
`∥F(z)∥ ≤ √d` at the given point `z`, which the proof uses ("−∥F(z)∥·∥z̄ − z̃∥ ≥ −√d (√d/ν) β", p. 37) and
which Problem 8 does not supply; without it the inequality fails (`d = n = 1`, `A = 1`, `b = 0`,
`F ≡ −M`, `ν = β = 1/2`: `−M/2 ≤ −M + 1` is false for `M > 2`). The sets are nonempty and compact, so `sInf` is the minimum. -/
theorem lemma_D_6 {d n : ℕ} (P : QVIFun d n) (G L : ℝ) (hP : P.Promise G L)
    (z : Fin d → ℝ) (hz : z ∈ cube d) (hF : nrm (P.F z) ≤ Real.sqrt d)
    (ν β : ℝ) (hν : 0 < ν) (hβ : 0 < β) :
    sInf ((fun w => dot (P.F z) w) '' P.Q ν z) ≤
      sInf ((fun w => dot (P.F z) w) '' P.Q (ν + β) z) + d * β / ν := by sorry

end CoupledMinMaxHardness

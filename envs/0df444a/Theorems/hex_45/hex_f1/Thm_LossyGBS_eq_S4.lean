-- Prove2me | Theorems.hex_45.hex_f1.Thm_LossyGBS_eq_S4
-- name    : LossyGBS.eq_S4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:10.717494+00:00
-- url     : https://prove2.me/theorems/45f1d724-c630-5a31-9ab1-506f6424b7c8
-- title:
--   Eq. (S4) — $\Delta=\tfrac12(\sqrt A-\sqrt B)^2\ge4c_r\eta^2$, with Eq. (S2)
-- statement:
--   Let $r>0$ and $0\le\eta\le1$. Let $A=(2\beta^2+\kappa)/D_\eta$ and $B=2\beta^2/D_\eta$ be as in Eq. (S1). Put
--   $$t_*=\frac{\sqrt A-\sqrt B}{\sqrt A+\sqrt B},\qquad \Delta=\tfrac12(\sqrt A-\sqrt B)^2,\qquad u=n_0(1-\eta).$$
--
--   1. **(S2)** For the weight $w_{t_*}=1+t_*h$ ($h(1,1)=1$, $h(2,0)=h(0,2)=-1$, $h=0$ otherwise), $\mathbb E_pw_{t_*}^{-1}=1-\Delta$:
--   $$\frac{A}{1+t_*}+\frac{B}{1-t_*}+(1-A-B)=1-\Delta .$$
--   2. **Closed form.**
--   $$\Delta=\frac{\eta^2}{2D_\eta^3}\Big[\sqrt{u^2+n_0(n_0+1)}-\sqrt2\,u\Big]^2 .$$
--   3. **Lower bound.**
--   $$\Delta\ge4c_r\eta^2,\qquad c_r=\frac{[\sqrt{2n_0^2+n_0}-\sqrt2\,n_0]^2}{8(1+n_0)^3}.$$
--
--   The per-pair deficit $\Delta$ becomes the exponent $c_rN\eta^2$ of Theorem 1 after the $N/2$ independent pairs are combined.
--
--   Differences from the source:
--   - reading: E_p w_{t*}^{−1} for the pair law p → A/(1 + t*) + B/(1 − t*) + (1 − A − B); reason: w equals 1 off {(1,1), (2,0), (0,2)}, where the pair law has total mass 1 − A − B
--   - encoding: t* = (√A − √B)/(√A + √B), undefined at η = 0 where A = B = 0 → Lean division by zero gives t* = 0 at η = 0; reason: at η = 0 both sides of (S2) equal 1 and ∆ = 0, so the boundary case is the paper's (exact) one
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eqs. (S2), (S4), SM p. 1 (PDF 7)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace LossyGBS

/-- **Eq. (S4)** with **(S2)** (arXiv:2610.06526v1, SM p. 1, PDF 7).  For `r > 0` and `0 ≤ η ≤ 1`,
with `A = (2β² + κ)/D_η`, `B = 2β²/D_η` of Eq. (S1), `t_* = (√A − √B)/(√A + √B)` and
`∆ = ½(√A − √B)²`:
1. (S2) `E_p w_{t_*}⁻¹ = A/(1 + t_*) + B/(1 − t_*) + (1 − A − B) = 1 − ∆`;
2. with `u = n₀(1 − η)`, `∆ = η²/(2D_η³) [√(u² + n₀(n₀ + 1)) − √2 u]²`;
3. `∆ ≥ 4 c_r η²`, `c_r = [√(2n₀² + n₀) − √2 n₀]²/(8(1 + n₀)³)`. -/
theorem eq_S4 (r : ℝ) (hr : 0 < r) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let A := pairA r η
    let B := pairB r η
    let t := (Real.sqrt A - Real.sqrt B) / (Real.sqrt A + Real.sqrt B)
    let u := n0 r * (1 - η)
    A / (1 + t) + B / (1 - t) + (1 - A - B) = 1 - pairDelta r η ∧
    pairDelta r η = η ^ 2 / (2 * pairD r η ^ 3) *
      (Real.sqrt (u ^ 2 + n0 r * (n0 r + 1)) - Real.sqrt 2 * u) ^ 2 ∧
    4 * cr r * η ^ 2 ≤ pairDelta r η := by sorry

end LossyGBS

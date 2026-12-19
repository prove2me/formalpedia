-- Prove2me | Theorems.hex_25.hex_b1.Thm_UniformKIV_F1_conditional_bound
-- name    : UniformKIV.F1_conditional_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:35:12.016252+00:00
-- url     : https://prove2.me/theorems/25b11827-3749-5469-b39e-1e7841b9dc67
-- title:
--   Feasible bootstrap error conditionally on the data (Lemmas F.10, F.12, F.13)
-- statement:
--   Consider a KIV model satisfying the standing conditions, $n\ge1$, $\mu,\lambda>0$ and $\eta\in(0,1)$, with $\delta_B:=3\delta\le1/2$ and $\delta_z\le1/2$. Fix a sample $D$ that lies in the ten events of `F1Good` (Lemmas E.3–E.5, F.5–F.8) and satisfies $\|T_{\mu,\lambda}^{-1}(\hat T_\mu-T_\mu)\|_{op}\le\delta$ (Lemma E.10). Let $B=\frac1n\sum_{i,j}(\hat V_i-\hat V_j)h_{ij}/\sqrt2$ be the feasible bootstrap and $Z_B=\frac1n\sum_{i,j}(V_i-V_j)h_{ij}/\sqrt2$ the infeasible one, with i.i.d. $N(0,1)$ multipliers $h_{ij}$. Then, with probability at least $1-2\eta$ over the multipliers,
--
--   $$\|B-Z_B\|_{H_x}\le C_\eta\Big[\frac1\lambda A+\frac1{\lambda\sqrt\mu}B+\frac1{\sqrt{\lambda\mu}}C+\frac1{\sqrt\lambda\,\mu}D\Big],\qquad C_\eta=1+\sqrt{2\log(1/\eta)},$$
--
--   where $A,B,C,D$ are the quantities printed in Theorem F.1. They depend on the sample through $\Delta_h=\|h_0-\hat h\|$ and $\Delta_{h_{\mu,\lambda}}=\|h_{\mu,\lambda}-\hat h\|$.
--
--   The proof writes $B-Z_B=\Delta_1+\Delta_2$ (Lemma F.13). Conditionally on the data, $\Delta_1$ and $\Delta_2$ are linear images of a Gaussian vector, and the Gaussian norm bound (Lemma B.9) controls them by $C_\eta$ times the square root of their second moments. Lemmas F.10 and F.12 bound these second moments on the data events, using the resolvent identities of Lemmas F.3, F.4 and F.11.
--
--   **Formalization Note.** The probability is the measure under `multLaw n` of the multipliers for which `boundF1 < ‖bootB - ZB‖`; the sample is fixed. The ten data events are the predicate `F1Good` of the definition file `UniformKIV_F1Events`.
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, Lemma F.10 (pp. 77–80), Lemma F.11 (p. 80), Lemma F.12 (pp. 81–85), Lemma F.13 (p. 86), Lemmas F.3–F.4 (pp. 71–72), Lemma B.9 (p. 36), and the proof of Theorem F.1 (pp. 86–88).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates
import Definitions.hex_7e.hex_90.Def_UniformKIV_F1Events

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.F1_conditional_bound {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (n : ℕ) (hn : 1 ≤ n) (μ lam η : ℝ) (hμ : 0 < μ) (hlam : 0 < lam)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hδB : 3 * deltaOp M κx κz n μ lam η ≤ 1 / 2) (hδz : deltaZ M κz n μ η ≤ 1 / 2)
    (D : Fin n → 𝒵 × 𝒳 × ℝ) (hD : F1Good M κx κz σbar n D μ η)
    (hop : ‖TmlInv M μ lam ∘L (TmuHat M n D μ - Tmu M μ)‖ ≤ deltaOp M κx κz n μ lam η) :
    (multLaw n {hm | boundF1 M κx κz σbar n D μ lam η <
      ‖bootB M n D μ lam hm - ZB M n D μ lam hm‖}).toReal ≤ 2 * η := by sorry

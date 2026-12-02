-- Prove2me | Theorems.hex_47.hex_69.Thm_DynPrincipalAgent_HJB_drift_integrableOn
-- name    : DynPrincipalAgent.HJB.drift_integrableOn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:38:37.691763+00:00
-- url     : https://prove2.me/theorems/47695f70-8662-5809-b1de-6b2d233fe2d6
-- title:
--   Integrability of the forward-utility drift of a fixed type
-- statement:
--   Let Assumption 2.2 hold and fix a type $\theta$. Let $\eta$ and $Z$ be processes and $\omega$ a path such that $r\mapsto\eta_r(\omega)$ and $r\mapsto Z_r(\omega)$ are Borel measurable on $[0,T]$. Let $0\le a\le b\le T$, and suppose that on $[a,b]$ the payment is bounded, $-K\le\eta_s(\omega)\le C_0$, and the sensitivity is square integrable, $\int_a^b|Z_r(\omega)|^2dr<\infty$. Then the drift of the forward utility (2.14) of type $\theta$,
--   $$r\mapsto f(\theta;r,\eta_r(\omega))+H(\theta;r,Z_r(\omega)),$$
--   is Lebesgue integrable on $[a,b]$.
--
--   Measurability comes from the joint measurability of $f$, $h$ and $\partial_\alpha h$ in Assumption 2.2. The map $(s,z)\mapsto I^h(\theta;s,z)$ is measurable on $[0,T]\times\mathbb R$ because $I^h(\theta;s,z)<x$ iff $z<\partial_\alpha h(\theta;s,x)$. Integrability comes from the bounds
--   $$|f(\theta;r,\eta)|\le|f(\theta;0,-K)|+\rho(T)\quad\text{and}\quad0\le H(\theta;r,z)\le\frac{\Lambda_0}{2}z^2$$
--   of (2.12), together with the monotonicity of $f$ in $\eta$ and its uniform continuity in time. The lemma guarantees that the forward utility of an agent of any fixed type has continuous paths whenever $\eta$ is bounded and $Z\in L^2$. This is used to show that quitting times are attained in the proof of Proposition 6.1 (i).
--
--   **Formalization Note** Path measurability is stated for the time-clamped paths $r\mapsto\eta_{\min(r^+,T)}(\omega)$, which is what progressive measurability provides.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Assumption 2.2 (p. 8), (2.12) (p. 9), forward process (2.14) (p. 10).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem drift_integrableOn {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} (η Z : ℝ≥0 → Ω → ℝ) (ω : Ω) {a b : ℝ≥0} (hb : b ≤ M.T)
    (K : ℝ) (hηm : Measurable fun r : ℝ => η (min r.toNNReal M.T) ω)
    (hZm : Measurable fun r : ℝ => Z (min r.toNNReal M.T) ω)
    (hηb : ∀ s : ℝ≥0, a ≤ s → s ≤ b → -K ≤ η s ω ∧ η s ω ≤ M.C₀)
    (hZ2 : IntegrableOn (fun r : ℝ => (Z r.toNNReal ω) ^ 2) (Icc (a : ℝ) b)) :
    IntegrableOn (M.drift θ η Z ω) (Icc (a : ℝ) b) := by sorry
end DynPrincipalAgent.HJB

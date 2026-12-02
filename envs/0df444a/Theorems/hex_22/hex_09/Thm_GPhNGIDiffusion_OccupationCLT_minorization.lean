-- Prove2me | Theorems.hex_22.hex_09.Thm_GPhNGIDiffusion_OccupationCLT_minorization
-- name    : GPhNGIDiffusion.OccupationCLT.minorization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:21:07.519334+00:00
-- url     : https://prove2.me/theorems/22099960-9462-539f-82ca-7541e5f78b7a
-- title:
--   Doeblin minorization of the diffusion transition kernel on balls
-- statement:
--   Let $(X^x_t)_{t\ge0}$ be the strong solution of the piecewise Ornstein–Uhlenbeck SDE $dX_t=g(X_t)\,dt+\sigma\,dB_t$, $X_0=x$, of the $GI/Ph/n+M$ diffusion model, where $\sigma\sigma'$ is uniformly positive definite (nondegenerate noise) and $g$ is globally Lipschitz. Write $P_T(x,\cdot)=\mathbb P(X^x_T\in\cdot)$ for its transition kernel.
--
--   For every time $T>0$ and every radius $r\in\mathbb R$ there are a constant $\alpha\in(0,1)$ and a probability measure $\nu$ on $\mathbb R^d$ such that
--
--   $$
--   P_T(x,\cdot)\ \ge\ \alpha\,\nu(\cdot)\qquad\text{for all }x\in\mathbb R^d\text{ with }|x|\le r .
--   $$
--
--   That is, every ball is a *small set* for the time-$T$ skeleton chain. Together with the Lyapunov drift of Lemma A.1 this is the second hypothesis of Harris' theorem, which yields the exponential ergodicity of $(X_t)$ asserted in Dieker–Gao (Theorem 3) and used in Lemma A.1(ii) of the source.
--
--   **Formalization Note** The inequality is between measures on $\mathbb R^d$ (`ENNReal.ofReal α • ν ≤ P.map (X x T)`), i.e. it holds for every Borel set.
-- source:
--   Jin, Pang, Xu, Xu, An approximation to the invariant measure of the limiting diffusion of G/Ph/n+GI queues in the Halfin–Whitt regime and related asymptotics, arXiv:2209.07361v1, Appendix A, Lemma A.1(ii) (exponential ergodicity, citing Dieker–Gao, Ann. Appl. Probab. 23 (2013), proof of Theorem 3); the minorization (small-set) condition is Assumption 2 of Hairer–Mattingly, arXiv:0810.2777

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem minorization {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (T : ℝ≥0) (hT : 0 < T) (r : ℝ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ ν : Measure (E d), IsProbabilityMeasure ν ∧
      ∀ x : E d, ‖x‖ ≤ r → ENNReal.ofReal α • ν ≤ P.map (X x T) := by sorry

end GPhNGIDiffusion.OccupationCLT

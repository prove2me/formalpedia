-- Prove2me | Theorems.hex_41.hex_0f.Thm_ProcessingNetworks_FluidStability_fluid_limit_F_T_equivalence_pos
-- name    : ProcessingNetworks.FluidStability.fluid_limit_F_T_equivalence_pos
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T12:28:07.653067+00:00
-- url     : https://prove2.me/theorems/410f896a-7405-55de-9932-8dc23ee5e875
-- title:
--   Lemma 6.8 with positive service means
-- statement:
--   Fix a sample point of a stochastic processing network for which the service-time strong law (2.15) and the negligible scaled maximum condition (6.38) hold. Let $m_j>0$ denote the mean service time at activity $j$, let $x_n$ be arbitrary initial states, and let $r_n$ be real scaling parameters tending to infinity. At every fixed $t\ge 0$, the limit of the scaled completion count exists if and only if the limit of the scaled effort exists. When these limits exist they satisfy
--   $$
--   m_j\lim_{n\to\infty}\frac{F_j^{x_n}(r_nt)}{r_n}
--   =\lim_{n\to\infty}\frac{T_j^{x_n}(r_nt)}{r_n}.
--   $$
--
--   This is Lemma 6.8 with the positive service mean in the book's Assumption 2.1 made explicit. It transfers fluid convergence from service effort to completions.
-- source:
--   J. G. Dai and J. M. Harrison, Processing Networks, Lemma 6.8 and Assumption 2.1, https://spnbook.org/book/dhbook.pdf

import Mathlib
import Definitions.hex_54.hex_61.Def_ProcessingNetworks_Stability_MarkovRepresentation
import Definitions.hex_43.hex_19.Def_ProcessingNetworks_FluidStability_FluidEquationData
import Definitions.hex_3d.hex_d9.Def_ProcessingNetworks_Stability_SPNModel
import Definitions.hex_85.hex_0e.Def_ProcessingNetworks_FluidStability_SPNProcessFamily

namespace ProcessingNetworks.FluidStability

open MeasureTheory ProbabilityTheory Filter ProcessingNetworks.Stability

/-- Lemma 6.8 with positive service means, Dai & Harrison p. 116 (PDF p. 132): fix `ω` at which the SLLN (2.15) for service
times and the negligibility condition (6.38) both hold. For an arbitrary sequence of initial
states `{xₙ}` and an arbitrary sequence of scaling parameters `{rₙ} ⊂ ℝ_{≥0}` with `rₙ → ∞`, and
each `t ≥ 0`: `lim_{n→∞} (1/rₙ) F^{xₙ}_j(rₙt,ω)` exists iff `lim_{n→∞} (1/rₙ) T^{xₙ}_j(rₙt,ω)`
exists (6.41)-(6.42); furthermore, denoting by `F̂_j(t)`, `T̂_j(t)` the limits when they exist,
`m_j F̂_j(t) = T̂_j(t)` (6.43). -/
theorem fluid_limit_F_T_equivalence_pos
    {Xstate : Type*} [Countable Xstate] {Ω : Type*} [MeasureSpace Ω] {I J K : ℕ}
    {N : ℝ → Ω → Fin J → ℕ} {Z : ℝ → Ω → Fin I → ℕ}
    {Mrep : MarkovRepresentation Xstate I J N Z} {sd : SPNData I J K}
    {dat : FluidEquationData I J K} {E : Fin I → ℝ → Ω → ℕ} {v : Fin J → ℕ → Ω → ℝ}
    {φ : Fin J → ℕ → Ω → Fin I → ℕ} (fam : SPNProcessFamily Mrep sd dat E v φ) (ω : Ω)
    (hm : ∀ j, 0 < dat.m j)
    (h215 :
      ∀ j, Tendsto (fun n : ℕ => (∑ ℓ ∈ Finset.range n, v j ℓ ω) / n) atTop (nhds (dat.m j)))
    (h638 :
      ∀ j, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ⨆ ℓ ∈ Finset.range n, v j ℓ ω) atTop
        (nhds 0))
    (x : ℕ → Xstate) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) (t : ℝ) (ht : 0 ≤ t) (j : Fin J) :
    ((∃ Fhj : ℝ, Tendsto (fun n => (r n)⁻¹ * (fam.F (x n) (r n * t) ω j : ℝ)) atTop (nhds Fhj)) ↔
     (∃ Thj : ℝ, Tendsto (fun n => (r n)⁻¹ * fam.T (x n) (r n * t) ω j) atTop (nhds Thj))) ∧
    (∀ Fhj Thj : ℝ,
      Tendsto (fun n => (r n)⁻¹ * (fam.F (x n) (r n * t) ω j : ℝ)) atTop (nhds Fhj) →
      Tendsto (fun n => (r n)⁻¹ * fam.T (x n) (r n * t) ω j) atTop (nhds Thj) →
      dat.m j * Fhj = Thj) := by sorry

end ProcessingNetworks.FluidStability

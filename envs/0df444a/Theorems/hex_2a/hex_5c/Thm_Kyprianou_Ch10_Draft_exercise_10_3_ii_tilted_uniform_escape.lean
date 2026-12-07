-- Prove2me | Theorems.hex_2a.hex_5c.Thm_Kyprianou_Ch10_Draft_exercise_10_3_ii_tilted_uniform_escape
-- name    : Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_uniform_escape
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T00:52:56.008603+00:00
-- url     : https://prove2.me/theorems/2a5c4235-10b9-543c-b1cd-9d1c40e4468d
-- title:
--   Uniform escape of tilted transitions from compacts (Exercise 10.3(ii), Lemma 2)
-- statement:
--   Uniform escape of the size-biased transition kernel from compacts, for a critical continuous-state branching process. Let $Y$ be a continuous-state branching process with branching mechanism $\psi$, no killing, right slope $\rho = 0$ at the origin, $\psi' \to \infty$ at infinity, and the Grey tail condition, and let $Q_t(y, \cdot)$ be the size-biased transition kernel, which weights the mass $m$ at time $t$ by the factor $m/y$ against the transition law from $y$. Then, for every level $b$ and every $\delta > 0$,
--
--   $$\n\sup_{y \ge \delta} Q_t(y, [0, b]) \longrightarrow 0\n$$
--
--   as $t \to \infty$, where the supremum is taken over all finite masses $y \ge \delta$. The pointwise version in $y$ is the marginal escape of the tilted law; the new content is the uniformity in $y \ge \delta$. Together with the tilted path Markov property, cadlag paths, and the fact that the reconstructed tilted path never hits $0$, this uniform escape closes Exercise 10.3(ii) in Kyprianou (2006) by a skeleton argument: returns below any level $b$ at arbitrarily late times have tilted measure $0$.
--
--   **Formalization Note** Lean writes time as $\mathbb{R}_{\ge 0}$ and mass as $\mathbb{R}_{\ge 0}^{\infty}$; the kernel is `sizeBiasedTransition`, with Dirac conventions at $y = 0$ and $y = \top$.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.3, part ii (original physical PDF pages [300, 301]; Original PDF SHA-256 3696f4b3373cabcd968e300994fdd70a04df97b57a16837ad672bac5a1c269bf); Missing Lemma 2 as stated in the part-ii repair verdict (ex103-repair/partii/VERDICT.md).

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_ce.hex_45.Def_Kyprianou_Ch10_SizeBiasedTransition
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_uniform_escape :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (rho : EReal) →
  0 ≤ rho → T.killing = 0 →
  Tendsto
    (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
    atTop atTop →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    (rho = 0 →
    ∀ (b δ : Time), 0 < δ →
      Tendsto (fun t : Time =>
        ⨆ (y : Mass) (_ : (δ : Mass) ≤ y) (_ : y ≠ ⊤),
          sizeBiasedTransition Y t y (Set.Iic (b : Mass)))
        atTop (nhds 0)) := by sorry

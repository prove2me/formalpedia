-- Prove2me | Theorems.hex_19.hex_e5.Thm_MindUploadOpen_StableNeuralLimit_general_uniqueness_question
-- name    : MindUploadOpen.StableNeuralLimit.general_uniqueness_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:29:03.535257+00:00
-- url     : https://prove2.me/theorems/19e516c5-cc13-5a2b-b01f-c2bbc5bfe4d1
-- title:
--   Open problem: is the limit law unique for all indices and general drift?
-- statement:
--   The question is whether, for every positive finite time horizon, $0<\alpha<2$, nonnegative Brownian noise strength, real mean coupling coefficient, initial probability distribution, and Lipschitz drift and bounded Lipschitz activation, exactly one solution law satisfies the self-consistent limit equation. Neither $\alpha<1$ nor non-affine drift is excluded.
-- source:
--   Jonathan Touboul, Universality in randomly connected neural networks: old and new on a conjecture of Geman and Hwang, arXiv:2610.38893v1, 28 October 2026, https://arxiv.org/html/2610.38893v1 . Sections 5.4 and 6 explicitly leave uniqueness for alpha<1 or nonlinear f open. The target is the positive uniqueness formulation of this open question, incorporating the known existence of Theorem 5.2(i). It does not assert convergence of finite neural networks to the putative limit, nor any self-averaging claim for a fixed quenched neuron.

import Definitions.hex_59.hex_96.Def_MOP_StableNeuralLimit

noncomputable section
open MeasureTheory MindUploadOpen.StableNeuralLimit

theorem MindUploadOpen.StableNeuralLimit.general_uniqueness_question
    (T : Horizon) (α noise μ : ℝ) (hα : 0 < α ∧ α < 2) (hnoise : 0 ≤ noise)
    (μ₀ : ProbabilityMeasure ℝ) (f S : ℝ → ℝ) (K : NNReal)
    (hf : LipschitzWith K f) (hS : LipschitzWith K S) (hb : boundedActivation S) :
    ∃! Q : ProbabilityMeasure (Path T), LimitLaw T α noise μ μ₀ f S Q := by
  sorry

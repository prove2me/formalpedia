-- Prove2me | Theorems.hex_2d.hex_cc.Thm_ManyServerQED_Scheduling_queue_hjb_joint_limit_filtered_brownian
-- name    : ManyServerQED.Scheduling.queue_hjb_joint_limit_filtered_brownian
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-26T03:19:48.792939+00:00
-- url     : https://prove2.me/theorems/2dccbdd3-3f68-4540-ba32-1ef2628b8e74
-- title:
--   Filtered Brownian property of the queue limit noise
-- statement:
--   In any coupled joint queue subsequence limit, the standardized limit noise is Brownian with independent increments relative to a filtration containing the limiting past observations. In particular the limiting queue state is adapted to that filtration.
-- source:
--   Atar, Mandelbaum, and Reiman, Scheduling a multi class queue with many exponential servers, https://arxiv.org/abs/math/0407058

import Definitions.hex_42.hex_e3.Def_ManyServerQED_Scheduling_QueueHJBCompactPath
import Mathlib
import Definitions.hex_dd.hex_64.Def_ManyServerQED_Scheduling_HJBCostLimit
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_06.hex_1d.Def_ManyServerQED_Scheduling_Diffusion
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Definitions.hex_39.hex_49.Def_ManyServerQED_Scheduling_Policy

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

open ManyServerQED.Scheduling BellWilliams2001.ThresholdPolicy

theorem ManyServerQED.Scheduling.queue_hjb_joint_limit_filtered_brownian {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} [NeZero k] (M : SystemSequence Ω k)
    (Lt : (Fin k → ℝ) → (Fin k → ℝ) → ℝ) (ϱ mL mU γ : ℝ)
    (hA2 : Assumption2 Lt ϱ mL) (hA3 : M.Assumption3 mL mU) (hγ : 0 < γ)
    (u0 : Fin k → ℝ) (hu0 : u0 ∈ stdSimplex ℝ (Fin k))
    (X0 : ℕ → Fin k → ℕ) (x : Fin k → ℝ)
    (hX0 : Tendsto (fun n => M.Xhat0 n (X0 n)) atTop (𝓝 x))
    (X Ψ : ℕ → Ω → ℝ → Fin k → ℝ)
    (hpol : ∀ n, 1 ≤ n → M.IsSCP n (X0 n) (X n) (Ψ n) ∧ M.IsAdmissible n (X n) (Ψ n) ∧
      IsWorkConserving n (X n) (Ψ n))
    (f : (Fin k → ℝ) → ℝ) (hf : IsC2Pol f)
    (hHJB : IsHJBSolution M.diffData (costOfTilde Lt) γ f)

    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop)
    (d : QueueHJBPathSubseq M.P (queueHJBObservation M (costOfTilde Lt) γ u0 f X Ψ) s) :
    ∃ F : Filtration ℝ≥0 d.mΩ', IsStdFBrownian d.Q F d.noise ∧
      ∀ t, Measurable[F t] (d.state t) := by sorry

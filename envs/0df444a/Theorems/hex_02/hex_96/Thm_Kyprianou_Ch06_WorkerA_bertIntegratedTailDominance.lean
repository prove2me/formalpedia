-- Prove2me | Theorems.hex_02.hex_96.Thm_Kyprianou_Ch06_WorkerA_bertIntegratedTailDominance
-- name    : Kyprianou.Ch06.WorkerA.bertIntegratedTailDominance
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:17:26.343775+00:00
-- url     : https://prove2.me/theorems/02962dd0-75c6-57cf-9e3f-869c02ddd5c1
-- title:
--   Integrable jump ratio forces opposite integrated-tail dominance
-- statement:
--   If A and x/A(x) are nondecreasing on positive x, x/A(x) tends to zero at zero, the positive jump ratio is integrable on (0,1) and the large jump mass is finite, the truncated positive jump moment divided by A(x) tends to zero.
-- source:
--   Bertoin (1997), regularity of the half-line; Maller (2018), Lemma 4.7, specialised integrated-tail comparison.

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertIntegratedTailDominance (mu : Measure Real) (A : Real → ENNReal)
    (hm : Measurable A) (hA : MonotoneOn A (Ioi 0))
    (hr : MonotoneOn (fun x => ENNReal.ofReal x / A x) (Ioi 0))
    (hz : Tendsto (fun x => ENNReal.ofReal x / A x) (𝓝[>] 0) (𝓝 0))
    (hj : (∫⁻ u in Ioo (0 : Real) 1, ENNReal.ofReal u / A u ∂mu) ≠ ⊤)
    (ht : mu (Ici 1) ≠ ⊤) :
    Tendsto (fun x => ∫⁻ u in Ioi (0 : Real),
      ENNReal.ofReal (min x u) / A x ∂mu) (𝓝[>] 0) (𝓝 0) := by
  sorry

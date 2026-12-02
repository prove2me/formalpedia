-- Prove2me | Theorems.hex_42.hex_31.Thm_DeGiorgi_hasWeakPartials_of_global_smoothApprox
-- name    : DeGiorgi.hasWeakPartials_of_global_smoothApprox
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:11:55.241241+00:00
-- url     : https://prove2.me/theorems/42312ece-a4c6-5d06-917f-2af641251cdf
-- title:
--   De Giorgi: has Weak Partials of global smooth Approx
-- statement:
--   The De Giorgi construction uses the has Weak Partials of global smooth Approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothApproximation.lean#L1051-L1093
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothApproximation.lean#L1051-L1093

import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Definitions.hex_e5.hex_f1.Def_DeGiorgi_BallExtension_SmoothApproximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open SmoothApproximationInternal

theorem DeGiorgi.hasWeakPartials_of_global_smoothApprox
    {p : ℝ} (hp : 1 < p)
    {v : E → ℝ} {G : E → E} {Φ : ℕ → E → ℝ}
    (hv_memLp : MemLp v (ENNReal.ofReal p) volume)
    (hG_memLp : ∀ i : Fin d, MemLp (fun x => G x i) (ENNReal.ofReal p) volume)
    (hΦ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Φ n))
    (hΦ_cpt : ∀ n, HasCompactSupport (Φ n))
    (hΦ_fun :
      Tendsto
        (fun n => eLpNorm (fun x => Φ n x - v x) (ENNReal.ofReal p) volume)
        atTop (nhds 0))
    (hΦ_grad :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (Φ n) x) (EuclideanSpace.single i 1) - G x i)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0)) :
    ∀ i : Fin d, HasWeakPartialDeriv i (fun x => G x i) v Set.univ := by sorry

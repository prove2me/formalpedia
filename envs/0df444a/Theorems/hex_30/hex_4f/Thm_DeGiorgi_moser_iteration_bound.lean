-- Prove2me | Theorems.hex_30.hex_4f.Thm_DeGiorgi_moser_iteration_bound
-- name    : DeGiorgi.moser_iteration_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:53:31.887927+00:00
-- url     : https://prove2.me/theorems/304f295d-e700-53b5-8013-8175d1c23e46
-- title:
--   De Giorgi: moser iteration bound
-- statement:
--   The De Giorgi construction uses the moser iteration bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L309-L370
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Iteration.lean#L309-L370

import Definitions.hex_52.hex_de.Def_DeGiorgi_MoserIteration_CutoffPrep_PreEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_ff.hex_8c.Def_DeGiorgi_MoserIteration_Iteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moser_iteration_bound
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsub : IsSubsolution A.1 u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ p₀)
        (Metric.ball (0 : E) 1) volume) :
    ∀ n,
      IntegrableOn (fun x => |max (u x) 0| ^ moserExponentSeq d p₀ n)
        (Metric.ball (0 : E) (moserRadius n)) volume ∧
      moserIterNorm (d := d) (u := u) p₀ n ≤
        moserIterMajorant (d := d) A (u := u) p₀ n := by sorry

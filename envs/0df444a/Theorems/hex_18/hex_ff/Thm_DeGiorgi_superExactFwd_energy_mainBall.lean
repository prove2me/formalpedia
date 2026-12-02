-- Prove2me | Theorems.hex_18.hex_ff.Thm_DeGiorgi_superExactFwd_energy_mainBall
-- name    : DeGiorgi.superExactFwd_energy_mainBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:15:32.614274+00:00
-- url     : https://prove2.me/theorems/18ffd262-e3d8-5910-b52c-a96503c2e6dd
-- title:
--   De Giorgi: super Exact Fwd energy main Ball
-- statement:
--   The De Giorgi construction uses the super Exact Fwd energy main Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Energy.lean#L577-L641
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Energy.lean#L577-L641

import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
import Definitions.hex_c1.hex_89.Def_DeGiorgi_Supersolutions_ForwardIteration_Energy
import Theorems.hex_6a.hex_0e.Thm_DeGiorgi_superEpsSeq_pos

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 1000000

theorem DeGiorgi.superExactFwd_energy_mainBall
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hpInt :
      IntegrableOn (fun x => |u x| ^ p)
        (Metric.ball (0 : E) s) volume)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∀ n,
      let hwvBig : MemW1pWitness 2
          (superExactPowerCutoff η u (superEpsSeq n) (p / 2))
          (Metric.ball (0 : E) 1) :=
        superExactPowerCutoffWitness (d := d) (u := u) (η := η)
          (ε := superEpsSeq n) (a := p / 2) (s := s) (Cη := Cη)
          (superEpsSeq_pos n) (by linarith) (hsuper.1.someWitness)
          hη hη_bound hη_grad_bound hη_sub_ball
      let hwv : MemW1pWitness 2
          (superExactPowerCutoff η u (superEpsSeq n) (p / 2))
          (Metric.ball (0 : E) s) :=
        hwvBig.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 - p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s,
            superExactShiftPow (superEpsSeq n) p (u x) ∂volume := by sorry

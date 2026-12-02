-- Prove2me | Theorems.hex_3b.hex_11.Thm_DeGiorgi_superExactInv_energy_mainBall
-- name    : DeGiorgi.superExactInv_energy_mainBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:14:06.416783+00:00
-- url     : https://prove2.me/theorems/3b116fd9-26b9-5ef6-9cd7-d2c65de5b39f
-- title:
--   De Giorgi: super Exact Inv energy main Ball
-- statement:
--   The De Giorgi construction uses the super Exact Inv energy main Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseEnergy.lean#L577-L637
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseEnergy.lean#L577-L637

import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Definitions.hex_e2.hex_9b.Def_DeGiorgi_Supersolutions_Caccioppoli
import Definitions.hex_ca.hex_bc.Def_DeGiorgi_Supersolutions_InverseEnergy
import Theorems.hex_6a.hex_0e.Thm_DeGiorgi_superEpsSeq_pos

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 1000000

theorem DeGiorgi.superExactInv_energy_mainBall
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {p s Cη : ℝ}
    (hp : 0 < p)
    (hs : 0 < s) (hs1 : s ≤ 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∀ n,
      let hwvBig : MemW1pWitness 2
          (superExactPowerCutoff η u (superEpsSeq n) (-(p / 2)))
          (Metric.ball (0 : E) 1) :=
        superExactPowerCutoffWitness (d := d) (u := u) (η := η)
          (ε := superEpsSeq n) (a := -(p / 2)) (s := s) (Cη := Cη)
          (superEpsSeq_pos n) (by linarith) (hsuper.1.someWitness)
          hη hη_bound hη_grad_bound hη_sub_ball
      let hwv : MemW1pWitness 2
          (superExactPowerCutoff η u (superEpsSeq n) (-(p / 2)))
          (Metric.ball (0 : E) s) :=
        hwvBig.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
      ∫ x in Metric.ball (0 : E) s, ‖hwv.weakGrad x‖ ^ 2 ∂volume ≤
        2 * Cη ^ 2 * (A.1.Λ * (p / (1 + p)) ^ 2 + 1) *
          ∫ x in Metric.ball (0 : E) s,
            superExactShiftPow (superEpsSeq n) (-p) (u x) ∂volume := by sorry

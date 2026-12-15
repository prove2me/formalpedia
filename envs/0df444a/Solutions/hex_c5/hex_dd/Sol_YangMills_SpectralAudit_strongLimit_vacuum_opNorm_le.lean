-- Prove2me | solution 1 for YangMills.SpectralAudit.strongLimit_vacuum_opNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:11:36.317356+00:00
-- url     : https://prove2.me/submissions/78b6f21e-9524-40d3-8a92-504a8d751572

import Mathlib
import Theorems.hex_2e.hex_3e.Thm_YangMills_SpectralAudit_strongLimit_vacuum_bound
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem solution
    {ι : Type*} {l : Filter ι} [NeBot l]
    (S Q : ι → H →L[ℂ] H) (Sinf Qinf : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r)
    (hScontract : ∀ j x, ‖S j x‖ ≤ ‖x‖)
    (hQcontract : ∀ j x, ‖Q j x‖ ≤ ‖x‖)
    (hS : ∀ x, Tendsto (fun j => S j x) l (𝓝 (Sinf x)))
    (hQ : ∀ x, Tendsto (fun j => Q j x) l (𝓝 (Qinf x)))
    (hgap : ∀ j x, ‖S j (Q j x)‖ ≤ r * ‖Q j x‖) :
    ‖Sinf.comp Qinf‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  have hQinf : ‖Qinf x‖ ≤ ‖x‖ :=
    le_of_tendsto (hQ x).norm (Eventually.of_forall (fun j => hQcontract j x))
  calc
    ‖(Sinf.comp Qinf) x‖ = ‖Sinf (Qinf x)‖ := rfl
    _ ≤ r * ‖Qinf x‖ :=
      YangMills.SpectralAudit.strongLimit_vacuum_bound S Q Sinf Qinf hScontract hS hQ hgap x
    _ ≤ r * ‖x‖ := mul_le_mul_of_nonneg_left hQinf hr

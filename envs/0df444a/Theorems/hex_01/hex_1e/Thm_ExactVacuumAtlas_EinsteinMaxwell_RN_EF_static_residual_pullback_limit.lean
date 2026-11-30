-- Prove2me | Theorems.hex_01.hex_1e.Thm_ExactVacuumAtlas_EinsteinMaxwell_RN_EF_static_residual_pullback_limit
-- name    : ExactVacuumAtlas.EinsteinMaxwell.RN.EF.static_residual_pullback_limit
-- status  : Open
-- author  : @scuba8684
-- created : 2026-11-30T01:37:44.13113+00:00
-- url     : https://prove2.me/theorems/011e503d-7da0-443b-8a39-7acc4534eb29
-- title:
--   The ingoing Reissner–Nordström Einstein residual is the limit of the static residual pullback
-- statement:
--   At an ingoing Eddington–Finkelstein chart point of the Reissner–Nordström geometry, take static regular points with the same angular coordinates and convergent radii. The ingoing Einstein–Maxwell residual is the limit of the static Einstein–Maxwell residual pulled back using the Jacobian for dt = dv − dr/f(r). This includes ingoing horizon points by taking the limit through nonzero values of the lapse.
-- source:
--   He Wang, Exact Spacetime Atlas IV, RN/EFCert.lean and RN/EFTables.lean. Static chart: Müller and Grave, Catalogue of Spacetimes, https://arxiv.org/abs/0904.4184 . Existing Physlib static Einstein–Maxwell calculation https://prove2.me/theorems/173576ae-f54f-4c24-97f1-bd28b669a661 and Atlas certificate https://prove2.me/theorems/1aa65f0a-8826-4dab-a63e-243a77a24fbe .

import Definitions.hex_ca.hex_1e.Def_Atlas_EinsteinMaxwell_RN_Defs
import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Definitions.hex_f2.hex_98.Def_PhyslibCoordinateMaxwellStressEnergy
import Definitions.hex_7a.hex_12.Def_PhyslibReissnerNordstromCoordinates
import Definitions.hex_70.hex_16.Def_PhyslibStaticSphericalCoordinates
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.RN
open GeneralRelativity GeneralRelativity.ReissnerNordstrom
open Filter
open scoped Topology

theorem ExactVacuumAtlas.EinsteinMaxwell.RN.EF.static_residual_pullback_limit
    (M Q : ℝ) (x : Pt 4) (hx : x ∈ domRN) (i j : Fin 4) :
    let S : ReissnerNordstromSpacetime := ⟨M, Q⟩
    let J (p : S.toStaticSpherical.RegularPoint) (a b : Fin 4) : ℝ :=
      if a = 0 ∧ b = 1 then -1 / S.metricFn (p.x 1) else if a = b then 1 else 0
    ∃ p : ℕ → S.toStaticSpherical.RegularPoint,
      Tendsto (fun n => (p n).x 1) atTop (𝓝 (x 1)) ∧
      (∀ n, (p n).x 2 = x 2 ∧ (p n).x 3 = x 3) ∧
      Tendsto (fun n => ∑ a : Fin 4, ∑ b : Fin 4, J (p n) a i * J (p n) b j *
          (S.toCoordinateMetric.einsteinTensor (p n).x a b -
            8 * Real.pi * maxwellStressEnergyGaussian
              (S.toStaticSpherical.metricTensor (p n).x (p n).hr (p n).hf (p n).hsin)
              (S.coulombFieldStrength ((p n).x 1)) a b)) atTop
        (𝓝 (einsteinMaxwell (gRN M (Q ^ 2)) (giRN M (Q ^ 2)) (faradayRN Q) i j x)) := by sorry

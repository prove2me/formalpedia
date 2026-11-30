-- Prove2me | solution 2 for NoHair.kerr_inner_horizon_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @Igor Valuev
-- created : 2026-11-23T00:17:27.721084+00:00
-- url     : https://prove2.me/submissions/6f134ba3-ca5d-4993-bace-5e6a08189d62

import Theorems.hex_68.hex_f7.Thm_NoHair_kerrNewman_regularTensors
import Theorems.hex_89.hex_c7.Thm_NoHair_isElectrovac_of_coordinate_equations
import Theorems.hex_35.hex_93.Thm_NoHair_kerrNewman_einsteinMaxwell
import Theorems.hex_47.hex_8a.Thm_NoHair_kerrNewman_stationaryFlatEnd
import Theorems.hex_0d.hex_8e.Thm_NoHair_kerr_inner_horizon_flat_end
import Theorems.hex_4a.hex_e5.Thm_NoHair_kerr_inner_horizon_relative_causality
import Theorems.hex_4b.hex_ca.Thm_NoHair_kerr_inner_horizon_geometry
import Theorems.hex_3a.hex_0b.Thm_NoHair_kerr_inner_horizon_shell_not_exterior

open NoHair Set
open scoped ContDiff Manifold

private theorem explicitKerrWitness :
    let g := (kerrNewmanMetricField (5/2) 2 0)
    let F := (kerrNewmanFieldField 2 0)
    ∃ (T : VecField (kerrNewmanSpacetime 2))
      (φ : ℝ → kerrNewmanSpacetime 2 → kerrNewmanSpacetime 2)
      (E : AsymptoticallyFlatEnd g F φ),
      IsStationaryBlackHole g F T φ E ∧ (∀ x, F x = 0) ∧ IsAnalyticBilinField g ∧
      IsNondegenerateHorizon g F (futureEventHorizon g T E.region)
        (domainOfOuterCommunications g T E.region) ∧
      ¬ ∃ μ b : ℝ, IsKerrNewmanBlackHoleParams μ b 0 ∧
        IsKerrNewmanDOC g F (domainOfOuterCommunications g T E.region) μ b 0 := by
  let g := kerrNewmanMetricField (5/2) 2 0
  let F := kerrNewmanFieldField 2 0
  let A := {x : kerrNewmanSpacetime 2 | 1 < ksRadius 2 x.val}
  have hp : IsKerrNewmanBlackHoleParams (5/2) 2 0 := by norm_num [IsKerrNewmanBlackHoleParams]
  obtain ⟨hlor,hmetric,hfield⟩ := kerrNewman_regularTensors (5/2) 2 0
  obtain ⟨φ,_,hφ,hsym,_⟩ := kerrNewman_stationaryFlatEnd (5/2) 2 0 hp
  obtain ⟨E,hE⟩ := kerr_inner_horizon_flat_end φ hφ
  obtain ⟨T,hT,hP,hF,hGH⟩ := kerr_inner_horizon_relative_causality
  obtain ⟨han,hB,hC,hn⟩ := kerr_inner_horizon_geometry
  have hD : domainOfOuterCommunications g T E.region = A := by
    rw [domainOfOuterCommunications,hE,hP]
    exact inter_eq_right.mpr hF
  have hH : futureEventHorizon g T E.region=frontier A := by rw [futureEventHorizon,hE,hP]
  have hmat (y : E4) : kerrNewmanField 2 0 y = 0 := by
    ext μ ν
    simp [kerrNewmanField,coordPartial,kerrNewmanPotential]
  have hzero (x : kerrNewmanSpacetime 2) : F x=0 := by
    change matrixBilin (kerrNewmanField 2 0 x.val)=0
    rw [hmat]
    ext v w
    simp [matrixBilin,Matrix.toLinearMap₂'_apply]
  have hbh : IsStationaryBlackHole g F T φ E :=
    { lorentzian := hlor
      smooth_metric := hmetric
      smooth_field := hfield
      twoForm := by intro x v w; rw [hzero]; simp
      timeOrientation := hT
      electrovac := isElectrovac_of_coordinate_equations (kerrNewmanSpacetime 2)
        (kerrNewmanMetric (5/2) 2 0) (kerrNewmanField 2 0) (kerrNewman_einsteinMaxwell (5/2) 2 0)
      stationary := hsym
      globallyHyperbolic := hD.symm ▸ hGH
      blackHole_nonempty := by rw [blackHoleRegion,hE,hP]; exact hB
      horizon_connected := hH.symm ▸ hC }
  refine ⟨T,φ,E,hbh,hzero,han,?_,?_⟩
  · rw [hH,hD]; exact hn
  · rintro ⟨μ,b,hp',hdoc⟩
    change IsKerrNewmanDOC g F (domainOfOuterCommunications g T E.region) μ b 0 at hdoc
    rw [hD] at hdoc
    exact kerr_inner_horizon_shell_not_exterior μ b hp' hdoc

/-- The universal analytic vacuum uniqueness assertion in the milestone fails for this end. -/
theorem refutes_hawking_analytic_nondegenerate_vacuum : ¬ (∀ {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
    [IsManifold 𝓘(ℝ,E4) ∞ M] [IsManifold 𝓘(ℝ,E4) ω M]
    (g F : BilinField M) (T : VecField M) (φ : ℝ → M → M) (E : AsymptoticallyFlatEnd g F φ),
    IsStationaryBlackHole g F T φ E → (∀ x, F x = 0) → IsAnalyticBilinField g →
      IsNondegenerateHorizon g F (futureEventHorizon g T E.region)
        (domainOfOuterCommunications g T E.region) →
      ∃ m a : ℝ, IsKerrNewmanBlackHoleParams m a 0 ∧
        IsKerrNewmanDOC g F (domainOfOuterCommunications g T E.region) m a 0) := by
  intro uniqueness
  obtain ⟨T,φ,E,h,hvac,han,hnd,hfalse⟩ := explicitKerrWitness
  exact hfalse (uniqueness _ _ T φ E h hvac han hnd)

theorem solution :
    let g := (kerrNewmanMetricField (5/2) 2 0)
    let F := (kerrNewmanFieldField 2 0)
    ∃ (T : VecField (kerrNewmanSpacetime 2))
      (φ : ℝ → kerrNewmanSpacetime 2 → kerrNewmanSpacetime 2)
      (E : AsymptoticallyFlatEnd g F φ),
      IsStationaryBlackHole g F T φ E ∧ (∀ x, F x = 0) ∧ IsAnalyticBilinField g ∧
      IsNondegenerateHorizon g F (futureEventHorizon g T E.region)
        (domainOfOuterCommunications g T E.region) ∧
      ¬ ∃ μ b : ℝ, IsKerrNewmanBlackHoleParams μ b 0 ∧
        IsKerrNewmanDOC g F (domainOfOuterCommunications g T E.region) μ b 0 := explicitKerrWitness

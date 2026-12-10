-- Prove2me | Theorems.hex_32.hex_bf.Thm_Mata2024_Bridges_modelUpperEpisodeReserve
-- name    : Mata2024.Bridges.modelUpperEpisodeReserve
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:35:57.4222+00:00
-- url     : https://prove2.me/theorems/32bf3939-ec42-58d5-945e-db18f9a7397c
-- title:
--   modelUpperEpisodeReserve
-- statement:
--   A double-barrier reserve evolves as upper reflection during an actual upper episode.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_82.hex_68.Thm_Noba2021_Bridges_modelCanonicalEpisodeSpecification
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_91.hex_2f.Thm_Noba2021_Bridges_upperLegActualPrefix
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.modelUpperEpisodeReserve {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x : ℝ) (ha : 0<a) (U D : ℕ → Ω → WithTop ℝ≥0) :
    let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
    U 0=firstAbove (lower M x) a →
    (∀ n, (∀ ω, U n ω=⊤ → D n ω=⊤) ∧ (∀ ω, D n ω=⊤ → U (n+1) ω=⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => M.X (s+u) ω-M.X s ω)
          (D n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, D n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := A (fun u => -(M.X (s+u) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L)) →
    ∀ᵐ ω ∂P, ∀ n (s : ℝ≥0), U n ω=(s:WithTop ℝ≥0) →
      let p (u : ℝ≥0) := M.X (s+u) ω-M.X s ω
      ∀ u : ℝ≥0, (u:WithTop ℝ≥0)<A p →
        reserve M x (barrier M a x) (s+u) ω = a-(LevyExtrema.SBA.runSup p u-p u) := by sorry

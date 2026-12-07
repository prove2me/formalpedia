-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_mechanism_psi_slope_jumpfree
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T10:08:28.939643+00:00
-- url     : https://prove2.me/submissions/98d47383-bfea-4b12-b64b-351fcc2546ad

import Definitions.hex_49.hex_1a.Def_Kyprianou_Ch10_Wormhole_R5
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.NhdsWithin
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open Filter
open scoped Topology
theorem solution :
    ∀ (d : ℝ) (v : ℝ≥0),
      Kyprianou.Ch10.HasRightSlope
        (Kyprianou.Ch10.Mechanism.psi (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v))
        (-d) := by
  intro d v
  unfold Kyprianou.Ch10.HasRightSlope
  have hslope : (-d : EReal) = ((-d : ℝ) : EReal) := rfl
  rw [hslope]
  have hpsi : ∀ t : ℝ≥0,
      Kyprianou.Ch10.Mechanism.psi (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v) t
        = -(0 : ℝ≥0) - d * (t : ℝ) + (v : ℝ) * (t : ℝ) ^ (2 : ℕ) / 2 := by
    intro t
    have hj : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand t z ∂
        (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v).jumps) = 0 := by
      simp [Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
    simp only [Kyprianou.Ch10.Mechanism.psi]
    rw [hj]
    simp [Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism]
  have hval : ∀ theta : ℝ≥0, 0 < theta →
      (Kyprianou.Ch10.Mechanism.psi (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v) theta
          - Kyprianou.Ch10.Mechanism.psi
              (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v) 0)
          / (theta : ℝ) = -d + (v : ℝ) / 2 * (theta : ℝ) := by
    intro theta hθ
    have hθne : (theta : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hθ)
    rw [hpsi theta, hpsi 0]
    rw [div_eq_iff hθne]
    simp only [NNReal.coe_zero]
    ring
  have hid : Tendsto (fun theta : ℝ≥0 => (theta : ℝ))
      (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) (𝓝 ((0 : ℝ≥0) : ℝ)) := by
    rw [NNReal.tendsto_coe]
    exact Filter.Tendsto.mono_left (tendsto_id (x := 𝓝 (0 : ℝ≥0))) nhdsWithin_le_nhds
  have hcoeff : Tendsto (fun theta : ℝ≥0 => (v : ℝ) / 2 * (theta : ℝ))
      (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) (𝓝 (0 : ℝ)) := by
    have hcont : Continuous (fun z : ℝ => (v : ℝ) / 2 * z) :=
      continuous_const.mul continuous_id
    have h1 : Tendsto (fun z : ℝ => (v : ℝ) / 2 * z) (𝓝 ((0 : ℝ≥0) : ℝ))
        (𝓝 ((v : ℝ) / 2 * 0)) := by
      simpa only [NNReal.coe_zero] using (hcont.tendsto (0 : ℝ))
    have h2 : Tendsto (fun theta : ℝ≥0 => (v : ℝ) / 2 * (theta : ℝ))
        (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) (𝓝 ((v : ℝ) / 2 * 0)) := by
      simpa only [Function.comp_def] using h1.comp hid
    simpa using h2
  have hsum : Tendsto (fun theta : ℝ≥0 => (-d : ℝ) + (v : ℝ) / 2 * (theta : ℝ))
      (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) (𝓝 (-d : ℝ)) := by
    have h1 : Tendsto (fun _ : ℝ≥0 => (-d : ℝ))
        (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) (𝓝 (-d : ℝ)) := tendsto_const_nhds
    have h2 := h1.add hcoeff
    simpa using h2
  have hreal : Tendsto (fun theta : ℝ≥0 =>
        (Kyprianou.Ch10.Mechanism.psi
            (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v) theta
          - Kyprianou.Ch10.Mechanism.psi
              (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v) 0)
          / (theta : ℝ))
      (nhdsWithin (0 : ℝ≥0) (Set.Ioi 0)) (𝓝 (-d : ℝ)) := by
    refine (Filter.tendsto_congr' ?_).mpr hsum
    filter_upwards [self_mem_nhdsWithin] with theta hθ
    exact hval theta hθ
  exact (EReal.tendsto_coe (α := ℝ≥0)
    (f := nhdsWithin (0 : ℝ≥0) (Set.Ioi 0))
    (m := fun theta : ℝ≥0 =>
      (Kyprianou.Ch10.Mechanism.psi
          (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v) theta
        - Kyprianou.Ch10.Mechanism.psi
            (Kyprianou.Ch10.Wormhole.R5.jumpFreeMechanism 0 d v) 0)
          / (theta : ℝ))
    (a := -d)).mpr hreal

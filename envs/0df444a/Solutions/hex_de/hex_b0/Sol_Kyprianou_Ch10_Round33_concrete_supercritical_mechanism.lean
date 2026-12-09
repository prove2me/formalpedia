-- Prove2me | solution 1 for Kyprianou.Ch10.Round33.concrete_supercritical_mechanism
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T18:35:58.88747+00:00
-- url     : https://prove2.me/submissions/c86deb8e-e954-408b-b85e-3d0d630091ed

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

namespace Kyprianou.Ch10.Round33

def concreteT : Mechanism.Parameters where
  killing := 0
  drift := 1
  gaussianVariance := 1
  jumps := 0
  no_zero_atom := by simp
  second_order_integrable := by simp

theorem concreteT_killing : concreteT.killing = 0 := rfl

theorem concreteT_psi (theta : Time) :
    Mechanism.psi concreteT theta = (theta:ℝ)^2 / 2 - (theta:ℝ) := by
  simp only [Mechanism.psi, concreteT]
  simp
  ring

theorem concreteT_grows : MechanismGrows concreteT := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [Filter.eventually_ge_atTop (Real.toNNReal (max b 0 + 3))] with theta htheta
  rw [concreteT_psi]
  have hmax0 : (0:ℝ) ≤ max b 0 := le_max_right _ _
  have htheta' : max b 0 + 3 ≤ (theta:ℝ) := by
    have h1 : (Real.toNNReal (max b 0 + 3):ℝ) = max b 0 + 3 :=
      Real.coe_toNNReal _ (by linarith [hmax0])
    have h2 : (Real.toNNReal (max b 0 + 3):ℝ) ≤ (theta:ℝ) := by exact_mod_cast htheta
    linarith
  have htheta0 : (0:ℝ) ≤ (theta:ℝ) := theta.coe_nonneg
  have h2 : (2:ℝ) ≤ (theta:ℝ) := by linarith [hmax0]
  have hsub : max b 0 ≤ (theta:ℝ) - 2 := by linarith [hmax0]
  have hmul : 2 * max b 0 ≤ (theta:ℝ) * ((theta:ℝ) - 2) :=
    mul_le_mul h2 hsub (by linarith [hmax0]) htheta0
  calc
    b ≤ max b 0 := le_max_left _ _
    _ ≤ (theta:ℝ) * ((theta:ℝ) - 2) / 2 := by linarith
    _ = (theta:ℝ)^2 / 2 - (theta:ℝ) := by ring

theorem concreteT_supercritical (hg : MechanismGrows concreteT) :
    SupercriticalMechanism (Mechanism.psi concreteT) := by
  have hkill : concreteT.killing = 0 := concreteT_killing
  obtain ⟨r, hr, hroot, hpos⟩ :=
    Kyprianou.Ch10.Grey.largest_mechanism_root_exists_and_tail_positive concreteT hkill hg
  have hr0 : 0 < r := by
    by_contra hn
    have hrz : r = 0 := le_antisymm (le_of_not_gt hn) r.2
    subst hrz
    have hone : (0 : Time) < 1 := by exact_mod_cast (show (0:ℝ) < 1 by norm_num)
    have h1 := hpos 1 hone
    rw [concreteT_psi] at h1
    norm_num at h1
  have hrootpos : 0 < Progeny.rightmostRoot (Mechanism.psi concreteT) := by
    rw [hroot]
    exact ENNReal.coe_pos.mpr hr0
  exact (Kyprianou.Ch10.Grey.positive_root_iff_supercritical concreteT hkill hg).mp hrootpos

theorem concrete_supercritical_mechanism_bundle :
    ∃ (T : Mechanism.Parameters),
      T.killing = 0 ∧
      (∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) ∧
      MechanismGrows T ∧
      SupercriticalMechanism (Mechanism.psi T) := by
  refine ⟨concreteT, concreteT_killing, ?_, concreteT_grows, ?_⟩
  · intro theta; exact concreteT_psi theta
  · exact concreteT_supercritical concreteT_grows

end Kyprianou.Ch10.Round33

theorem solution :
    ∃ (T : Mechanism.Parameters),
      T.killing = 0 ∧
      (∀ theta : Time, Mechanism.psi T theta = (theta:ℝ)^2 / 2 - (theta:ℝ)) ∧
      MechanismGrows T ∧
      SupercriticalMechanism (Mechanism.psi T) := by
  exact Kyprianou.Ch10.Round33.concrete_supercritical_mechanism_bundle

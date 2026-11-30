-- Prove2me | solution 1 for Kyprianou.Ch05.scaledPotentialPositiveMassDataV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:38:22.03246+00:00
-- url     : https://prove2.me/submissions/43f0fcfe-7b60-4261-8094-b68a41715afd

import Theorems.hex_dc.hex_0c.Thm_Kyprianou_Ch05_finiteLaplaceCompactMass
import Theorems.hex_50.hex_8b.Thm_Kyprianou_Ch05_karamataDilationLaplace
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Normalised potential measures have finite compact masses and the exact scaling formula. -/
theorem solution (U : Measure Real) (k : Real → Real)
    (hfin : ∀ t, 0 < t → positiveLaplace U t < ⊤) :
    let M : Real → Measure Real := fun x => if 0 < x then
      ENNReal.ofReal (k x) • Measure.map (fun z : Real => z/x) U else 0
    (∀ x b : Real, 0 < b → M x (Icc 0 b) < ⊤) ∧
    (∀ x b : Real, 0 < x → 0 ≤ k x → 0 < b →
      (M x (Icc 0 b)).toReal = (U (Icc 0 (b*x))).toReal * k x) := by
  dsimp only
  let M : Real → Measure Real := fun x => if 0 < x then
    ENNReal.ofReal (k x) • Measure.map (fun z : Real => z/x) U else 0
  change (∀ x b : Real, 0 < b → M x (Icc 0 b) < ⊤) ∧ _
  have hM (x : Real) : positiveLaplace (M x) 1 < ⊤ := by
    by_cases hx : 0 < x
    · simp only [M,if_pos hx,karamataDilationLaplace U x (k x) 1 hx]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin _ (one_div_pos.mpr hx))
    · simp [M,hx,positiveLaplace]
  refine ⟨fun x b _ => finiteLaplaceCompactMass (M x) 1 zero_lt_one (hM x) b,?_⟩
  intro x b hx hk hb
  have he : (fun z : Real => z/x) ⁻¹' Icc 0 b = Icc 0 (b*x) := by
    ext z
    change 0 ≤ z/x ∧ z/x ≤ b ↔ 0 ≤ z ∧ z ≤ b*x
    rw [le_div_iff₀ hx,div_le_iff₀ hx,zero_mul]
  simp only [M,if_pos hx,Measure.smul_apply,
    Measure.map_apply (by fun_prop : Measurable (fun z : Real => z/x)) measurableSet_Icc,
    he,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hk,mul_comm]

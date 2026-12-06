-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.mem_unitsLevel_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:40:33.300651+00:00
-- url     : https://prove2.me/submissions/cb5c89a3-dc2f-47f9-bed2-f0f41e6e7adb

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Theorems.hex_ff.hex_f1.Thm_GroundTheory_Global_DirichletHecke_mem_units_of_norm_padicRingEquiv_eq_one
import Theorems.hex_7c.hex_e8.Thm_GroundTheory_Global_DirichletHecke_valued_le_exp_neg_iff
import Theorems.hex_24.hex_cb.Thm_GroundTheory_Global_mem_unitsLevel
import Theorems.hex_9b.hex_48.Thm_GroundTheory_Global_unitsLevel_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
end DirichletHecke
end
end GroundTheory.Global
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {v : HeightOneSpectrum (𝓞 ℚ)}
theorem solution (a : (v.adicCompletion ℚ)ˣ) (n : ℕ) :
    a ∈ unitsLevel v n ↔ ‖padicRingEquiv v (a : v.adicCompletion ℚ)‖ = 1 ∧
      ‖padicRingEquiv v (a : v.adicCompletion ℚ) - 1‖ ≤ ((prime v : ℝ) ^ n)⁻¹ := by
  rw [mem_unitsLevel, ← map_one (padicRingEquiv v), ← map_sub, ← valued_le_exp_neg_iff]
  refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine norm_padicRingEquiv_eq_one ?_
    rw [← unitsLevel_zero, mem_unitsLevel]
    refine ⟨h, ?_⟩
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [h, map_one, max_self]
    simp
  · have h0 := mem_units_of_norm_padicRingEquiv_eq_one h
    rw [← unitsLevel_zero, mem_unitsLevel] at h0
    exact h0.1

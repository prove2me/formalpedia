-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.lt_norm_mul_qs_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:45:48.162046+00:00
-- url     : https://prove2.me/submissions/6d6efb58-3b3f-4ac9-9dd7-947ba5f62b0c

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Theorems.hex_9a.hex_c4.Thm_GroundTheory_Automorphic_GodementJacquet_norm_mul_qs_pow
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Polynomial GJMatrix
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {m : ℕ} [NeZero m] [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin m) F × H) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {α : ℂ} (hα0 : α ≠ 0) {s : ℂ}
    (hs : s.re < Real.logb (LocalField.residueCard F) ‖α‖ / m + m) :
    ((LocalField.residueCard F : ℝ) ^ m) ^ (-(m : ℤ)) < ‖α * qs F s ^ m‖ := by
  have hq : (1 : ℝ) < LocalField.residueCard F := by exact_mod_cast LocalField.one_lt_residueCard
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [norm_mul_qs_pow, ← Real.rpow_logb (by linarith) hq.ne' (norm_pos_iff.2 hα0),
    ← Real.rpow_add (by linarith), ← Real.rpow_natCast, ← Real.rpow_intCast,
    ← Real.rpow_mul (by linarith)]
  refine Real.rpow_lt_rpow_of_exponent_lt hq ?_
  have : s.re * m < Real.logb (LocalField.residueCard F) ‖α‖ + m * m := by
    have := (lt_div_iff₀ hm).1 (show s.re - m < Real.logb (LocalField.residueCard F) ‖α‖ / m by
      linarith)
    linarith
  push_cast
  nlinarith
end GroundTheory.Automorphic.GodementJacquet

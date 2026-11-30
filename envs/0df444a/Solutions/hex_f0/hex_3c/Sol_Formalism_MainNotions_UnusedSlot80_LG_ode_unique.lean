-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LG.ode_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:15:19.404973+00:00
-- url     : https://prove2.me/submissions/439aac74-1fc8-45f3-92ba-1a988fc1709d

import Mathlib
import Definitions.hex_a3.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsOfGrading
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_d9.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorLevelsUnramifiedStatement
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LG
open PowerSeries
variable {O : Type} [CommRing O]
open PowerSeries
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [BinomialRing R] [Algebra R O]
variable [IsDomain O] [CharZero O]
namespace Formalism.MainNotions.UnusedSlot80.LG
theorem _root_.solution (c : O) {F G : PowerSeries O} (h0 : constantCoeff F = constantCoeff G)
    (hF : (1 + X) * derivative O F = algebraMap O (PowerSeries O) c * F)
    (hG : (1 + X) * derivative O G = algebraMap O (PowerSeries O) c * G) : F = G := by
  have hH : (1 + X) * derivative O (F - G) = algebraMap O (PowerSeries O) c * (F - G) := by
    rw [map_sub]; linear_combination hF - hG
  have key : ∀ k, coeff k (F - G) = 0 := by
    intro k
    induction k with
    | zero => rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0,
        sub_self]
    | succ k ih =>
      have e := congrArg (coeff k) hH
      rw [add_mul, one_mul, map_add, ← Algebra.smul_def, map_smul, smul_eq_mul, ih, mul_zero,
        coeff_derivative] at e
      have hx : coeff k (X * derivative O (F - G)) = 0 := by
        rcases k with _ | j
        · exact coeff_zero_X_mul _
        · rw [coeff_succ_X_mul, coeff_derivative, ih, zero_mul]
      rw [hx, add_zero] at e
      exact (mul_eq_zero.mp e).resolve_right (Nat.cast_add_one_ne_zero k)
  ext k
  have := key k
  rw [map_sub, sub_eq_zero] at this
  exact this
end Formalism.MainNotions.UnusedSlot80.LG

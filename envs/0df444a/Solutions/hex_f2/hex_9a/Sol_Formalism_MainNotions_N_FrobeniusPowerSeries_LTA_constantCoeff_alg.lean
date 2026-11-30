-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LTA.constantCoeff_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:39:07.670517+00:00
-- url     : https://prove2.me/submissions/99657395-7b79-4dc1-a5e9-e2b2c8570f01

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
import Theorems.hex_e6.hex_fa.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTA_alg_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTA
open PowerSeries
variable {O : Type*} [CommRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LTA
theorem _root_.solution (h : O⟦X⟧ →ₐ[O] O⟦X⟧) (hX : constantCoeff (h X) = 0) (k : O⟦X⟧) :
    constantCoeff (h k) = constantCoeff k := by
  obtain ⟨m, hm⟩ : ∃ m : O⟦X⟧, k = m * X + C (constantCoeff k) := by
    first
    | exact ⟨_, PowerSeries.eq_shift_mul_X_add_const k⟩
    | exact ⟨PowerSeries.mk fun p => coeff (p + 1) k, by
        ext n; rcases n with _ | n <;> simp [PowerSeries.coeff_succ_mul_X]⟩
  rw [hm]
  simp [hX, alg_C]
end Formalism.MainNotions.N.FrobeniusPowerSeries.LTA

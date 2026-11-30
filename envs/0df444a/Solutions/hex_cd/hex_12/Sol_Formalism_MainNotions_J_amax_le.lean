-- Prove2me | solution 1 for Formalism.MainNotions.J.amax_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:17:59.654813+00:00
-- url     : https://prove2.me/submissions/5111e604-7668-46bf-a8a8-35ecd76de3d0

import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_db.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_AlcoveOf
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Theorems.hex_8e.hex_b3.Thm_Formalism_MainNotions_J_aTop_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {D : D7} {L : SizeData₂ D} {Cn : ℝ} (hW : WtsL D L Cn) (u : D.what₂.Word) :
    (product_first_zeroth_parts.amax D u : ℝ) ≤ 2 * L.sc.a := by
  have key : product_first_zeroth_parts.amax D u ≤ ⌊2 * L.sc.a⌋ := by
    unfold product_first_zeroth_parts.amax
    rw [Finset.fold_max_le]
    refine ⟨?_, fun τ hτ => ?_⟩
    · rw [Int.le_floor]
      push_cast
      unfold Scale.a
      exact mul_nonneg (by norm_num) (mul_nonneg (by linarith [L.sc.one_lt_alt]) (Real.exp_pos _).le)
    · have htop : flipTwoThree.IsTop D τ := by
        unfold product_first_zeroth_parts.tops topsOf at hτ
        exact (Finset.mem_filter.mp hτ).2
      rw [Int.le_floor, aTop_eq]
      have h := ((hW u τ).2.1 htop).2.1
      unfold Scale.a
      exact h
  exact Int.le_floor.mp key
end Formalism.MainNotions.J

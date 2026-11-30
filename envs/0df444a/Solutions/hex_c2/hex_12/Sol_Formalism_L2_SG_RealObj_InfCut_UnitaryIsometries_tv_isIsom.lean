-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.tv_isIsom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:54:47.707886+00:00
-- url     : https://prove2.me/submissions/a96746aa-09b2-4021-af61-5304e7d45d92

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Theorems.hex_fc.hex_81.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_sub_right
import Theorems.hex_69.hex_8e.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_conj
import Theorems.hex_75.hex_fa.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_smul_left
import Theorems.hex_b0.hex_af.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_sub_left
import Theorems.hex_f5.hex_2a.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_tv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
theorem _root_.solution (u : Fin n → ℂ) {ξ : ℂ} (hξ : ξ + conj ξ = ξ * conj ξ * hJ ε u u) : IsIsom ε (tv ε u ξ) := by
  intro x y
  rw [tv_apply, tv_apply, hJ_sub_left, hJ_sub_right, hJ_sub_right, hJ_smul_left, hJ_smul_left,
    hJ_smul_right, hJ_smul_right, hJ_conj ε x u, map_mul]
  linear_combination (-(conj (hJ ε u x)) * hJ ε u y) * hξ
end Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries

-- Prove2me | solution 1 for Formalism.L2.Th1.A.formal_group_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:09:33.693668+00:00
-- url     : https://prove2.me/submissions/0292405b-63e9-4d53-ae69-a74a375f5e8e

import Definitions.hex_31.hex_7c.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementG
import Definitions.hex_e6.hex_90.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowBasic
import Definitions.hex_73.hex_95.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowThird
import Definitions.hex_08.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CompInv
import Definitions.hex_5f.hex_72.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_CurveSer
import Definitions.hex_ec.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_EqWSerSubst
import Definitions.hex_6c.hex_11.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_LogExp
import Definitions.hex_f4.hex_2f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalGroupEqWSeries
import Definitions.hex_93.hex_71.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalLogarithmBaseChange
import Theorems.hex_61.hex_92.Thm_Formalism_L2_Th1_A_Fgl2_inv_map
import Theorems.hex_04.hex_83.Thm_Formalism_L2_Th1_A_Fgl2_inv_field
import Theorems.hex_a4.hex_ca.Thm_Formalism_L2_Th1_A_Univ_map_eq
import Theorems.hex_1f.hex_60.Thm_Formalism_L2_Th1_A_Univ_ps_transfer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
namespace Formalism.L2.Th1.A
theorem _root_.solution : FglInv.{u} := by
  intro R _ W
  have h1 := Fgl2.inv_map Univ.ι Univ.W₀
  rw [Fgl2.inv_field] at h1
  have h2 := Univ.ps_transfer W (A := MvPowerSeries.subst (![X, iSer Univ.W₀] : Fin 2 → Univ.Z⟦X⟧) (fgl Univ.W₀))
    (B := 0) (by rw [h1, map_zero])
  rw [map_zero, Fgl2.inv_map, Univ.map_eq] at h2
  exact h2
end Formalism.L2.Th1.A

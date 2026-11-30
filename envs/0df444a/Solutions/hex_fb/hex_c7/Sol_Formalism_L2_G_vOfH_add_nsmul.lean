-- Prove2me | solution 1 for Formalism.L2.G.vOfH_add_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:13:27.706551+00:00
-- url     : https://prove2.me/submissions/fe924cae-18eb-41a1-9f02-489a63ec8287

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Theorems.hex_8a.hex_52.Thm_Formalism_L2_G_orbOf_mul_pow
import Theorems.hex_eb.hex_37.Thm_Formalism_L2_G_tau_add_nsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
namespace Formalism.L2.G
theorem _root_.solution (φ : Formalism.HC.Frame) (h t : φ.A) (i : ℕ) : vOfH φ h (t + i • h) = vOfH φ h t := by
  unfold vOfH
  rw [tau_add_nsmul, orbOf_mul_pow]
end Formalism.L2.G

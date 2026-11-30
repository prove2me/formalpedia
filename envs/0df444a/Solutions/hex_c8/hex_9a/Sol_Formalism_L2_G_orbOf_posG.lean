-- Prove2me | solution 1 for Formalism.L2.G.orbOf_posG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:25:20.128043+00:00
-- url     : https://prove2.me/submissions/c86f235d-6237-4d75-8d93-d56e0a88ab61

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Theorems.hex_8a.hex_52.Thm_Formalism_L2_G_orbOf_mul_pow
import Theorems.hex_1f.hex_50.Thm_Formalism_L2_G_orbOf_orbRep
import Theorems.hex_03.hex_b8.Thm_Formalism_L2_G_posG_apply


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
variable {G : Type} [Group G] [Finite G] [OrbSec G] (z : G)
namespace Formalism.L2.G
theorem _root_.solution (v : Fin (nOrb z)) (s : Fin (orderOf z)) : orbOf z (posG z ⟨v, s⟩) = v := by
  rw [posG_apply, orbOf_mul_pow, orbOf_orbRep]
end Formalism.L2.G

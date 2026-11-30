-- Prove2me | solution 1 for Formalism.L2.G.bsH_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:46:59.655131+00:00
-- url     : https://prove2.me/submissions/805fe63c-b5ff-4ab2-a10b-1203f550cb5a

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Theorems.hex_8f.hex_eb.Thm_Formalism_L2_G_vOfH_bsH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
section Generic
variable {G : Type} [Group G] [Finite G] [OrbSec G] (z : G)
end Generic
private theorem bsH_eq_of_vOfH_eq (φ : Formalism.HC.Frame) (h x y : φ.A) (hxy : vOfH φ h x = vOfH φ h y) :
    bsH φ h x = bsH φ h y := by
  unfold bsH
  rw [hxy]
end Formalism.L2.G
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
namespace Formalism.L2.G
theorem _root_.solution (φ : Formalism.HC.Frame) (h t : φ.A) : bsH φ h (bsH φ h t) = bsH φ h t := by
  exact bsH_eq_of_vOfH_eq φ h _ _ (vOfH_bsH φ h t)
end Formalism.L2.G

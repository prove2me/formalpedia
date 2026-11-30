-- Prove2me | solution 1 for Formalism.L2.G.orbRep_vOfH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:27.520235+00:00
-- url     : https://prove2.me/submissions/763d7559-ae82-4882-8fa4-ef9cca0a1404

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
import Theorems.hex_96.hex_36.Thm_Formalism_L2_G_bsH_eq_bsA
import Theorems.hex_57.hex_50.Thm_Formalism_L2_G_orbRep_of_mk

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
private theorem orbRep_vOfH_eq_secPsi_tau1P (φ : Formalism.HC.Frame) (h t : φ.A) :
    orbRep (zH φ h) (vOfH φ h t) = secPsi φ (zH φ h) (tau1P φ t) := by
  have hv : (QuotientGroup.mk (tau1P φ t) : φ.Psi ⧸ Subgroup.zpowers (zH φ h)) =
      orbEquiv (zH φ h) (vOfH φ h t) :=
    ((orbEquiv (zH φ h)).apply_symm_apply _).symm
  have hz : ((zH φ h : φ.Psi) : φ.GG).1 = 1 := rfl
  have hs : OrbSec.sec (zH φ h) (tau1P φ t) = secPsi φ (zH φ h) (tau1P φ t) := if_pos hz
  rw [orbRep_of_mk _ _ _ hv, hs]
end Formalism.L2.G
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
namespace Formalism.L2.G
theorem _root_.solution (φ : Formalism.HC.Frame) (h t : φ.A) : orbRep (zH φ h) (vOfH φ h t) = tau1P φ (bsH φ h t) := by
  rw [orbRep_vOfH_eq_secPsi_tau1P, bsH_eq_bsA]
  exact Subtype.ext rfl
end Formalism.L2.G

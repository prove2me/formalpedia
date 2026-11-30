-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.Vsp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:13:30.540583+00:00
-- url     : https://prove2.me/submissions/0840011f-a3de-449a-9c00-3a1c2f3afb3d

import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_c0.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OneMemDualWeyl
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (Kf : Type) [Field Kf] {n' m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (hdom : IsDominant lam0) :
    Vsp Kf lam0 = tensorLat Kf Kf (fun s => dualWeyl Kf (m + 1) (m + 1) (nuOf (lamAt lam0 s))) := by
  unfold Vsp
  congr 1
  funext s
  rw [if_pos (kp_lamAt_antitone lam0 hdom s)]
end Formalism.MainNotions.flipOneThree.Pf

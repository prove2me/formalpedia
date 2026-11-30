-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.dstar_def_of_vol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:31:41.878746+00:00
-- url     : https://prove2.me/submissions/fa6d56c8-60ff-446a-8015-d6f8c09bf3a9

import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
import Theorems.hex_14.hex_52.Thm_Formalism_MainNotions_Inhab_idxSigR_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7)
    (h : letI := D.host.cmStar; D.vol (D.sp.Y 0) = volFor D.R D.host.g D.dsig D.what₂.Dstar) :
    D.what₂.Dstar = DstarD D := by
  have h1 : 0 < idxSigR D.R D.host.g := idxSigR_pos _ _ D.host.g_prime
  have h2 : 0 < ∏ ρ, D.dsig ρ := Finset.prod_pos fun ρ _ => D.dsig_pos ρ
  show D.what₂.Dstar = volY0 D * idxSigR D.R D.host.g * ∏ ρ, D.dsig ρ
  unfold volY0
  rw [h, volFor]
  field_simp
end Formalism.MainNotions.Inhab

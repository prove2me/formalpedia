-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Cnt.LatOf_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:35:57.187666+00:00
-- url     : https://prove2.me/submissions/f7c4d6c3-993b-43f0-9152-afd7259f19ca

import Definitions.hex_3f.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IsLatticeBetween
import Definitions.hex_37.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulMemLatOf
import Theorems.hex_5f.hex_84.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_red_surj
import Theorems.hex_ac.hex_39.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Cnt_psi_mem_LatOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
open Formalism.MainNotions.G
variable {W Qq F : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field F] [Algebra W F] {n : ℕ}
variable {π : W}
variable [IsDomain W] [IsPrincipalIdealRing W] [IsFractionRing W Qq]
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Cnt
theorem _root_.solution (h : Res π F) (g : Matrix (Fin n) (Fin n) Qq) (hg : IsUnit g.det)
    {U U' : Submodule F (Fin n → F)} (he : LatOf (W := W) g U = LatOf (W := W) g U') : U = U' := by
  ext z
  obtain ⟨w, rfl⟩ := red_surj h z
  rw [← psi_mem_LatOf (W := W) g hg, ← psi_mem_LatOf (W := W) g hg, he]
end Formalism.MainNotions.FormalGroupSystem.Pf.Cnt

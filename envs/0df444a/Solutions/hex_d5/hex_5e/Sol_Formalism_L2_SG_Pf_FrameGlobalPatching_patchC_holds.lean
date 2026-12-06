-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.patchC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:42.682142+00:00
-- url     : https://prove2.me/submissions/e3d677ec-4145-43fd-9d95-33c7daa5a717

import Mathlib
import Definitions.hex_a7.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BcPFrame
import Definitions.hex_86.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrGlobOfFstar
import Theorems.hex_5f.hex_23.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_locFullC_holds
import Theorems.hex_4b.hex_0f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_patchC_of_full


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V))
namespace Formalism.L2.SG.Pf.FrameGlobalPatching
theorem _root_.solution : PatchC Zd u u' F0 what₂ := patchC_of_full Zd (locFullC_holds Zd u u' F0 what₂)
end Formalism.L2.SG.Pf.FrameGlobalPatching

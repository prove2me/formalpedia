-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.frGlob_of_fstar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:50:05.370703+00:00
-- url     : https://prove2.me/submissions/8f8836c5-c70b-48f4-9ea8-bd1870db58ec

import Mathlib
import Definitions.hex_a7.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BcPFrame
import Definitions.hex_86.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrGlobOfFstar
import Theorems.hex_d5.hex_5e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_patchC_holds
import Theorems.hex_27.hex_5f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_frGlob_of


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
variable {Zd u u' F0 what₂}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching
theorem _root_.solution (hA : FStarC Zd u u' F0 what₂) : Formalism.L2.SG.Pf.PCount.FrGlob Zd u u' F0 what₂ :=
  frGlob_of Zd hA (patchC_holds Zd u u' F0 what₂)
end Formalism.L2.SG.Pf.FrameGlobalPatching

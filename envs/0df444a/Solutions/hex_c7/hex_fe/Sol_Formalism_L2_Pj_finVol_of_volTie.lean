-- Prove2me | solution 1 for Formalism.L2.Pj.finVol_of_volTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:07:49.736864+00:00
-- url     : https://prove2.me/submissions/33427226-e065-47ae-82c2-e1ba7ee32354

import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Theorems.hex_9f.hex_07.Thm_Formalism_L2_Pj_muQ_univ_eq_vol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory Formalism.L2.Theta
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.L2 Formalism.L2.Pj
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (h : VolTieG D) (V : HSp D) (hs : V.SigOK) : FinVol V := by
  show muQ V Set.univ ≠ 0 ∧ muQ V Set.univ ≠ ⊤
  rw [muQ_univ_eq_vol h V hs]
  exact ⟨(ENNReal.ofReal_pos.mpr (D.vol_pos V)).ne', ENNReal.ofReal_ne_top⟩
end Formalism.L2.Pj

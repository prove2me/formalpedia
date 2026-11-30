-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LsNc5.kap_measurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:14:56.612928+00:00
-- url     : https://prove2.me/submissions/85a53321-8839-4e88-8e04-5152ed90fd46

import Mathlib
import Definitions.hex_0d.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolNOfSteps
import Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
import Theorems.hex_64.hex_59.Thm_Formalism_L2_SG_Pf_LsNc5_hJ_continuous
import Theorems.hex_4c.hex_88.Thm_Formalism_L2_SG_Pf_LsNc5_xMat_entry_continuous
import Theorems.hex_5b.hex_1d.Thm_Formalism_L2_SG_Pf_LsNc5_mMat_entry_measurable
import Theorems.hex_a3.hex_4c.Thm_Formalism_L2_SG_Pf_LsNc5_reim_measurable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped ENNReal
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.LsNc5
theorem _root_.solution : Measurable (kap X u) := by
  refine measurable_pi_lambda _ fun i => ?_
  obtain ⟨v, c⟩ := i
  rcases c with ((⟨p, t⟩ | ⟨b, t⟩) | (⟨b, j, t⟩ | (⟨p, t⟩ | a)))
  · exact reim_measurable (xMat_entry_continuous X v p.1.1 p.1.2).measurable t
  · exact reim_measurable (hJ_continuous X v (fV X v b) (zV X u v)).measurable t
  · exact reim_measurable (hJ_continuous X v (fV X v b) (X.wfr u v j)).measurable t
  · exact reim_measurable (((mMat_entry_measurable X v p.1.1 p.1.2).sub
      (continuous_star.measurable.comp (mMat_entry_measurable X v p.1.2 p.1.1))).div_const 2) t
  · exact Complex.measurable_im.comp (mMat_entry_measurable X v a a)
end Formalism.L2.SG.Pf.LsNc5

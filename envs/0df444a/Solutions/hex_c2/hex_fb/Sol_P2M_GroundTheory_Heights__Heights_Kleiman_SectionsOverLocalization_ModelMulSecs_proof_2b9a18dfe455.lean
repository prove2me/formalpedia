-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelMulSecs_proof_2b9a18dfe455
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:35.6656+00:00
-- url     : https://prove2.me/submissions/b5a47e23-0fcb-416c-afe7-309843a5638c

import Mathlib
import Definitions.hex_3b.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherTail
import Definitions.hex_49.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastFurther
import Definitions.hex_72.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisExtra
import Definitions.hex_b8.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTer
import Definitions.hex_f7.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfPowRealises
import Theorems.hex_d4.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_tpow_e70b12063344
import Theorems.hex_84.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_LineBundle_tpow_toSubSystem_99110f33f8cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ModelMulSecs
theorem _root_.solution (hT : TensorRealises.Statement) (hB : BaseRealises.Statement) :
    ModelMulSecs.Statement := by
  intro F _ K _ _ ι _ Ω _ _ y k₀ N e hmod β Q hQ p j
  have h := realises_tpow hT hB hmod (β := β) (Q := Q) hQ p j
  rw [Kleiman.LineBundle.tpow_toSubSystem] at h
  exact h
end ModelMulSecs
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization

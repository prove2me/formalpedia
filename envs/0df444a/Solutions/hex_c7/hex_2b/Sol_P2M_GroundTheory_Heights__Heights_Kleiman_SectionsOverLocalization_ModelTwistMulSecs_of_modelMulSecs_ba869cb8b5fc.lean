-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelTwistMulSecs_of_modelMulSecs_ba869cb8b5fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:16.099035+00:00
-- url     : https://prove2.me/submissions/cfee85f2-0bef-46cf-acc9-68824e59e6d4

import Mathlib
import Definitions.hex_88.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraFurther
import Definitions.hex_f7.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfPowRealises
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_ce.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfModelMulSecs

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
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ModelTwistMulSecs
theorem _root_.solution (h : ModelMulSecs.Statement) : ModelTwistMulSecs.Statement :=
  fun F _ K _ _ ι _ Ω _ _ y k₀ N e hmod β Q hQ p m => h F K ι Ω y k₀ N e hmod β Q hQ p m
end ModelTwistMulSecs
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization

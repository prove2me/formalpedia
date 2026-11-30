-- Prove2me | solution 1 for Formalism.FN.minkowskiIIUpper
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T19:01:35.873221+00:00
-- url     : https://prove2.me/submissions/38d672c2-2f8b-4229-8a3d-41a4bc909c7d

import Definitions.hex_fd.hex_b5.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_MinkCore
import Definitions.hex_14.hex_50.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_GjLevel
import Definitions.hex_fb.hex_01.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_GjScale
import Definitions.hex_76.hex_19.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_SuccMin
import Definitions.hex_78.hex_51.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_AdaptedBasis
import Definitions.hex_52.hex_71.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_MeasureEqCovolumeMulVolumeImage
import Definitions.hex_89.hex_a5.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_NewtonSlope
import Definitions.hex_0e.hex_ff.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_MinkowskiIILowerOf
import Definitions.hex_30.hex_45.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_NPWDivision
import Definitions.hex_8d.hex_50.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_NPUnit
import Definitions.hex_61.hex_2b.Def_Formalism_SuccessiveMinima_MinkowskiIIUpper
import Theorems.hex_99.hex_90.Thm_Formalism_FN_existsAdaptedBasis
import Theorems.hex_d7.hex_a5.Thm_Formalism_FN_existsSuccessiveMinimaVectors
import Theorems.hex_77.hex_1b.Thm_Formalism_FN_minkCore_of
import Theorems.hex_01.hex_b4.Thm_Formalism_FN_minkowskiIIUpper_of
import Theorems.hex_a8.hex_22.Thm_Formalism_FN_partialBoxVolumeMonotoneStep
import Theorems.hex_52.hex_8b.Thm_Formalism_FN_partialBoxVolumeScaling


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FN
namespace Formalism.FN
theorem _root_.solution : MinkowskiIIUpper :=
  minkowskiIIUpper_of (minkCore_of partialBoxVolumeMonotoneStep partialBoxVolumeScaling) existsSuccessiveMinimaVectors
    existsAdaptedBasis
end Formalism.FN

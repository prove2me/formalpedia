-- Prove2me | solution 1 for Formalism.L2.DIV.BrJ.branching_interlacing_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:05:46.881723+00:00
-- url     : https://prove2.me/submissions/6771551a-57d5-4292-8d3d-a0841e6f1cba

import Mathlib
import Definitions.hex_7a.hex_30.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GTLower
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLd
import Definitions.hex_d7.hex_32.Def_Formalism_LocalToGlobal_Divisibility_BrJoint
import Theorems.hex_75.hex_5a.Thm_PI_WGL_gTLower_of
import Theorems.hex_1d.hex_55.Thm_gTLower_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.BrJ
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2.DIV.BrJ
theorem _root_.solution : PrimeDegreeVariant.Conclusion6 := by
  intro n N h lam sg hI
  exact _root_.gTLower_of Formalism.BasicNotions.factDelDualNabla n N h lam sg hI
end Formalism.L2.DIV.BrJ

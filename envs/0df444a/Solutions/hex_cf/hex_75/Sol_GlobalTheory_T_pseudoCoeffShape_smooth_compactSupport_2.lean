-- Prove2me | solution 2 for GlobalTheory.T.pseudoCoeffShape_smooth_compactSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:10:54.993349+00:00
-- url     : https://prove2.me/submissions/6477728a-44a5-40ab-b793-9186c6a69e50

import Mathlib
import Definitions.hex_fb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoCoeffShapeSmoothCompactSupport
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_84.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoCoeffShapeSmoothCompactSupportStatement
import Theorems.hex_e5.hex_0e.Thm_GlobalTheory_ShapeSmoothFinite_stShape


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.PsCo.Pc1.StShape := by
  first | exact @GlobalTheory.ShapeSmoothFinite.stShape | exact GlobalTheory.ShapeSmoothFinite.stShape | (intros; apply GlobalTheory.ShapeSmoothFinite.stShape <;> assumption)
end _root_.GlobalTheory.T

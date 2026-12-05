-- Prove2me | solution 1 for GlobalTheory.T.pseudoCoeffShape_smooth_compactSupport
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:27:02.597846+00:00
-- url     : https://prove2.me/submissions/6c8ca8ac-2ddc-433a-b2da-ce569660cb54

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
theorem solution : GlobalTheory.PsCo.Pc1.StShape := by
  first | exact @GlobalTheory.ShapeSmoothFinite.stShape | exact GlobalTheory.ShapeSmoothFinite.stShape | (intros; apply GlobalTheory.ShapeSmoothFinite.stShape <;> assumption)

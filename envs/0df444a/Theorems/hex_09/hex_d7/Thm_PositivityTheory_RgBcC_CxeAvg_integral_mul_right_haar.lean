-- Prove2me | Theorems.hex_09.hex_d7.Thm_PositivityTheory_RgBcC_CxeAvg_integral_mul_right_haar
-- name    : PositivityTheory.RgBcC.CxeAvg.integral_mul_right_haar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:19:24.254354+00:00
-- url     : https://prove2.me/theorems/09d76e4c-631b-506c-b906-4f1a51b94bab
-- title:
--   Cxe Avg: integral mul right haar
-- statement:
--   The Cxe Avg construction uses the integral mul right haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/IntegralMulRightHaar.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/LeftEquivariantFunctions/ComplexMatrixCalculus/HaarGramPositivity/IntegralMulRightHaar.lean#L48-L53

import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_47.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_IntegralMulRightHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxeAvg
open PositivityTheory.RgTw (Mat)
variable {n : ℕ}

theorem PositivityTheory.RgBcC.CxeAvg.integral_mul_right_haar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : UK n → E) (g : UK n) :
    ∫ x, f (x * g) ∂(Measure.haar : Measure (UK n)) = ∫ x, f x ∂(Measure.haar : Measure (UK n)) := by sorry

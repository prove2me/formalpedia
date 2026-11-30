-- Prove2me | solution 1 for Formalism.MainNotions.RadialRules.theorem_c_mono_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:41:04.948325+00:00
-- url     : https://prove2.me/submissions/2d46e11e-040f-41d8-82ff-e1c9f637e01e

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Theorems.hex_4f.hex_b3.Thm_Formalism_MainNotions_RadialRules_big_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory TensorProduct
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRules
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.MainNotions.RadialRules
theorem _root_.solution (D : Formalism.BasicNotions.D7) {C C' : ℝ} (Cv C1 C2 : ℝ) (hc : C ≤ C') (H : aux₃ D C Cv C1 C2) :
    aux₃ D C' Cv C1 C2 := by
  intro Lt u u' I hr hy hy' R hR
  obtain ⟨h, SS, p1, p2, p3, p4, p5, p6, p7, p8⟩ := H Lt u u' I hr hy hy' R hR
  refine ⟨h, SS, fun hh A mm hO hB => p1 hh A mm hO (big_mono hc hB), p2, p3, p4, ?_, p6, p7, p8⟩
  intro hh A mm hO w hw
  obtain ⟨f1, f2⟩ := p5 hh A mm hO w hw
  exact ⟨fun hB => f1 (big_mono hc hB), f2⟩
end Formalism.MainNotions.RadialRules

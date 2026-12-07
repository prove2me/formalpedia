-- Prove2me | solution 1 for P2M_GlobalTheory_T_mem_nonZeroDivisors_of_invertible_span_singleton__6333a1f9534a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:46.375489+00:00
-- url     : https://prove2.me/submissions/e8ef1fd8-5d6c-4eb4-a109-634daf162ec5

import Mathlib
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemNonZeroDivisorsOfInvertibleSpanSingleton
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_71.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemNonZeroDivisorsOfInvertibleSpanSingletonStatement
import Theorems.hex_29.hex_45.Thm_GlobalTheory_BSP_mem_nonZeroDivisors_of_invertible_span_singleton


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] (d : A), Module.Invertible A ↥(Ideal.span {d}) → d ∈ nonZeroDivisors A := by
  first | exact @GlobalTheory.BSP.mem_nonZeroDivisors_of_invertible_span_singleton | exact GlobalTheory.BSP.mem_nonZeroDivisors_of_invertible_span_singleton | (intros; apply GlobalTheory.BSP.mem_nonZeroDivisors_of_invertible_span_singleton <;> assumption)
end _root_.GlobalTheory.T

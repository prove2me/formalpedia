-- Prove2me | solution 1 for GlobalTheory.T.isUnit_delta_of_prism_ideal_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:49:39.514061+00:00
-- url     : https://prove2.me/submissions/5da94bd2-2cdd-4b6b-865a-c7e45f49c777

import Mathlib
import Definitions.hex_fd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDeltaOfPrismIdealEqSpan
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_77.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDeltaOfPrismIdealEqSpanStatement
import Theorems.hex_46.hex_13.Thm_P2M_GlobalTheory_BSP_isUnit___of_I_eq_span_6d2bafdce742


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (R : Type) [CommRing R] (B : Obj l R) (d : B.A), B.I = Ideal.span {d} → IsUnit (B.D.δ d) := by
  first | exact @GlobalTheory.BSP.isUnit_δ_of_I_eq_span | exact GlobalTheory.BSP.isUnit_δ_of_I_eq_span | (intros; apply GlobalTheory.BSP.isUnit_δ_of_I_eq_span <;> assumption)
end _root_.GlobalTheory.T

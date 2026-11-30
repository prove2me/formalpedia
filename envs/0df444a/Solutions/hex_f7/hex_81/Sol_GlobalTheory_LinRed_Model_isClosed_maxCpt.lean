-- Prove2me | solution 1 for GlobalTheory.LinRed.Model.isClosed_maxCpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:15:39.763324+00:00
-- url     : https://prove2.me/submissions/206ef7c8-75d2-4436-aa33-08b1d86f4049

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_99.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_FiniteDimensionalOfTrivialIsAdmOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.LinRed GlobalTheory.LinRed.Model
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.LinRed.Model
theorem _root_.solution {G : Set (Matrix (Fin n) (Fin n) ℂ)} (h : IsLinRed G) : IsClosed (maxCpt G) := by
  have hU : IsClosed (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := isClosed_unitary
  refine isClosed_of_closure_subset fun g hg => ?_
  have h2 : g ∈ Matrix.unitaryGroup (Fin n) ℂ := hU.closure_subset (closure_mono Set.inter_subset_right hg)
  exact ⟨h.closed g (IsUnit.of_mul_eq_one _ h2.2) (closure_mono Set.inter_subset_left hg), h2⟩
end GlobalTheory.LinRed.Model

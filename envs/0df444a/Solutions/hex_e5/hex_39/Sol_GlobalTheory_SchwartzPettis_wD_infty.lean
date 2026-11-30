-- Prove2me | solution 1 for GlobalTheory.SchwartzPettis.wD_infty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:02:53.800355+00:00
-- url     : https://prove2.me/submissions/e0f132d4-025d-4bc2-8277-7b9373b3fa1c

import Mathlib
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchwartzPettis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
namespace GlobalTheory.SchwartzPettis
theorem _root_.solution (k n : ℕ) (f : 𝓢(V, ℂ)) : wD k n f OnePoint.infty = 0 := rfl
end GlobalTheory.SchwartzPettis

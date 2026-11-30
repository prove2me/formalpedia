-- Prove2me | solution 1 for GlobalTheory.CubicalGlue.cov_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:23.949373+00:00
-- url     : https://prove2.me/submissions/02f5bedd-7939-4473-883a-25c00739b155

import Mathlib
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_be.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricLocalToGlobal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CubicalGlue
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.CubicalGlue
theorem _root_.solution {U V : Set E} (h : V ⊆ U) : cov V g ⊆ cov U g :=
  Set.prod_mono h subset_rfl
end GlobalTheory.CubicalGlue

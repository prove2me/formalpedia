-- Prove2me | solution 1 for GlobalTheory.T.folner_single_translate_proportion_tendsto_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:53:20.712605+00:00
-- url     : https://prove2.me/submissions/429c9c68-89e0-43a5-b6a1-bf6f0501271c

import Mathlib
import Definitions.hex_22.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FolnerSingleTranslateProportionTendstoOne
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_c1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FolnerSingleTranslateProportionTendstoOneStatement
import Theorems.hex_23.hex_14.Thm_GlobalTheory_SgInf_folner_single_translate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r : ℕ) (S : Set (Mat k r)) (μ : Measure (Mt k r)) (Om : ℕ → Set (Mt k r)), IsFolner S μ Om → ∀ p ∈ S, Filter.Tendsto (fun j => μ {s | s ∈ Om j ∧ lmulM p s ∈ Om j} / μ (Om j)) Filter.atTop (nhds 1) := by
  first | exact @GlobalTheory.SgInf.folner_single_translate | exact GlobalTheory.SgInf.folner_single_translate | (intros; apply GlobalTheory.SgInf.folner_single_translate <;> assumption)
end _root_.GlobalTheory.T

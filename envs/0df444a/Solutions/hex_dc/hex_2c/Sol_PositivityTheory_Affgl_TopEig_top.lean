-- Prove2me | solution 1 for PositivityTheory.Affgl.TopEig.top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:47:51.782595+00:00
-- url     : https://prove2.me/submissions/5ae311af-52cd-46b3-9a67-2ce3531d0405

import Definitions.hex_a8.hex_c7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_GenSpace
import Definitions.hex_71.hex_7e.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_TopEig
import Theorems.hex_a9.hex_68.Thm_PositivityTheory_Affgl_TopEig_cofin_Jc
import Theorems.hex_9b.hex_64.Thm_PositivityTheory_Affgl_TopEig_forms_subset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open PositivityTheory PositivityTheory.Affgl PositivityTheory.Affgl.TopEig
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Affgl.TopEig
theorem _root_.solution : (∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), GenFin E a) → GlobalTheory.Published.AutomorphicFormsFiniteGL := by
  intro h E _ _ _ a L hL W _ _ _ ρ hρ c
  have := h E a L hL W ρ hρ (Jc c) (cofin_Jc c)
  exact Submodule.finiteDimensional_of_le (Submodule.span_mono (forms_subset L ρ c))
end PositivityTheory.Affgl.TopEig

-- Prove2me | solution 1 for UpperTheory.Esk.MinkowskiBoundLemmas.Phi_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T17:19:51.47202+00:00
-- url     : https://prove2.me/submissions/63bf7628-ee0e-4802-8061-aeef01b876ec

import Mathlib
import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_e9.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_AMinkP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Module Finset
open UpperTheory UpperTheory.Esk UpperTheory.Esk.MinkowskiBoundLemmas
open scoped Classical
namespace UpperTheory.Esk.MinkowskiBoundLemmas
theorem _root_.solution (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (y : Ix F ⊕ Ix F → ℝ) :
    Phi F y = (B F (fun i => y (Sum.inl i)), B F (fun i => y (Sum.inr i))) := rfl
end UpperTheory.Esk.MinkowskiBoundLemmas

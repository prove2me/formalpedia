-- Prove2me | solution 1 for UpperTheory.Esk.FormsStableLemmas.M_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:10:24.96844+00:00
-- url     : https://prove2.me/submissions/d95d7734-64ca-4931-a53c-8486f4417e76

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_00.hex_ec.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HolomorphicOnHalfPlaneFinsetSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.FormsStableLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.FormsStableLemmas
theorem _root_.solution (k : I → ℕ) : D.M k = S D k := Submodule.span_eq (S D k)
end UpperTheory.Esk.FormsStableLemmas

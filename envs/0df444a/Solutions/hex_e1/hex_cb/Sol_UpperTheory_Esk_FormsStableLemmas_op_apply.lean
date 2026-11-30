-- Prove2me | solution 1 for UpperTheory.Esk.FormsStableLemmas.op_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:14:53.527858+00:00
-- url     : https://prove2.me/submissions/0cea46a6-40ad-4efa-b292-a41dc77a6ae1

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
omit [Fintype I]
namespace UpperTheory.Esk.FormsStableLemmas
theorem _root_.solution {ι : Type} [Fintype ι] (a : ι → Gf) (f : X I × Gf → ℂ) (p : X I × Gf) :
    Dat.Op a f p = ∑ i, f (p.1, p.2 * a i) := rfl
end UpperTheory.Esk.FormsStableLemmas

-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.umon_mul_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T17:07:28.727527+00:00
-- url     : https://prove2.me/submissions/1e9bafc6-0a2d-489e-831f-162c4d060ad2

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (u : Module.End K V) (hu : u ∈ Umon E) (a b : Fin n) : E a b * u ∈ Umon E :=
  Submonoid.mul_mem _ (Submonoid.subset_closure ⟨(a, b), rfl⟩) hu
end Formalism.MainNotions.TestSideWords

-- Prove2me | solution 1 for GlobalTheory.DetCondCheck.nonempty_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:57.231022+00:00
-- url     : https://prove2.me/submissions/702f94f4-a5c3-48d0-8903-644db95c14e6

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DetCondOfNotIsSquare
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DetCondCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.DetCondCheck
theorem _root_.solution (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    Nonempty (𝓞 E →+* k) :=
  ⟨((IsAlgClosed.lift : E →ₐ[ℚ] k) : E →+* k).comp (algebraMap (𝓞 E) E)⟩
end GlobalTheory.DetCondCheck

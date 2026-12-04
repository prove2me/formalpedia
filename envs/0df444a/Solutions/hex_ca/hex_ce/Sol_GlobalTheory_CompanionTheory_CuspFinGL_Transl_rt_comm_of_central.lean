-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspFinGL.Transl.rt_comm_of_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:31.025804+00:00
-- url     : https://prove2.me/submissions/02f54701-8999-41df-9d0a-c8df62651f24

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_1d.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreTranslatePreservesCuspSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspFinGL GlobalTheory.CompanionTheory.CuspFinGL.Transl
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.CuspFinGL.Transl
theorem _root_.solution {h : GA E a} (hc : ∀ g : GA E a, h * g = g * h) (x : GA E a) (φ : Sm E a) :
    rt E a x (rt E a h φ) = rt E a h (rt E a x φ) := by
  refine Subtype.ext (funext fun g => ?_)
  change φ.1 (g * x * h) = φ.1 (g * h * x)
  rw [mul_assoc g x h, mul_assoc g h x, hc x]
end GlobalTheory.CompanionTheory.CuspFinGL.Transl

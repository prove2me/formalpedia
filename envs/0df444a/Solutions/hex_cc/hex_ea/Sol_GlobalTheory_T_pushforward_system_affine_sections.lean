-- Prove2me | solution 1 for GlobalTheory.T.pushforward_system_affine_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:23:29.535671+00:00
-- url     : https://prove2.me/submissions/2bb24595-105e-4c09-b76b-d09b30099576

import Mathlib
import Definitions.hex_ce.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardSystemAffineSections
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_4d.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardSystemAffineSectionsStatement
import Theorems.hex_b6.hex_07.Thm_GlobalTheory_CompanionTheory_GE_Chart_chartIn_adjKer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X Z : Scheme.{0}} [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))] [IsLocallyNoetherian X] (φ : Z ⟶ X), φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A)) → ∀ {E : X.Modules}, IsCoherent E → ∀ {S : ℕ → Subobject E}, ClosedSys I E S → ∀ (B : Subobject ((Scheme.Modules.pullback φ).obj E)), (∀ e, B ⊔ powSub I _ (e + 1) = pullSys I φ E S e) → ∀ (V : X.Opens), IsAffineOpen V → ∀ x ∈ secs (adjKer φ B) V, ∀ n, ChartIn φ V (secsSub (S n) V) x := by
  first | exact @GlobalTheory.CompanionTheory.GE.Chart.chartIn_adjKer | exact GlobalTheory.CompanionTheory.GE.Chart.chartIn_adjKer | (intros; apply GlobalTheory.CompanionTheory.GE.Chart.chartIn_adjKer <;> assumption)
end _root_.GlobalTheory.T

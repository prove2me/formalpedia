-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.Step.incl_arrow_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:13.758496+00:00
-- url     : https://prove2.me/submissions/fdea5404-8f6b-4eff-b036-0707831f3a45

import Mathlib
import Definitions.hex_a3.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistSmulHomApp
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_ff.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSectionsStatement
import Definitions.hex_e3.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentSubobjectCoherentStatement
import Definitions.hex_f9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedPiecesGeneratedByIdealGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Step
namespace GlobalTheory.CompanionTheory.GE.Step
theorem _root_.solution {X : Scheme.{0}} {P : X.Modules} {S : ℕ → Subobject P}
    (hS : ∀ e, S (e + 1) ≤ S e) (e : ℕ) (V : X.Opens) (y : Γ((lvl S (e + 1) : X.Modules), V)) :
    (lvl S e).arrow.app V ((incl hS e).app V y) = (lvl S (e + 1)).arrow.app V y := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, incl_arrow]
end GlobalTheory.CompanionTheory.GE.Step

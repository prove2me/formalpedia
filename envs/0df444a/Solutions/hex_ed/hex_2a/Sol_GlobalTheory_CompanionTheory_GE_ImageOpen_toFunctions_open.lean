-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.ImageOpen.toFunctions_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:53:48.216244+00:00
-- url     : https://prove2.me/submissions/2f975164-52ce-4edd-99b0-07f80dd5095a

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_62.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobject
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.ImageOpen
attribute [local instance] algebraOfOver
namespace GlobalTheory.CompanionTheory.GE.ImageOpen
theorem _root_.solution {A : Type} [CommRing A] [IsNoetherianRing A] {X : Scheme.{0}}
    [X.Over (Spec (.of A))] (O : X.Opens) :
    letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ (X ↘ Spec (.of A))⟩
    ∀ (U : (O : Scheme.{0}).Opens) (r : A),
      (O.ι.appIso U).hom (toFunctions (A := A) (O.ι ''ᵁ U) r) = toFunctions (A := A) U r := by
  intro U r
  change (O.ι.appIso U).hom (X.presheaf.map (homOfLE le_top).op
      ((X ↘ Spec (.of A)).appTop ((Scheme.ΓSpecIso (.of A)).inv r))) =
    (O : Scheme.{0}).presheaf.map (homOfLE le_top).op
      ((O.ι ≫ (X ↘ Spec (.of A))).appTop ((Scheme.ΓSpecIso (.of A)).inv r))
  rw [Scheme.Hom.comp_appTop]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  rfl
end GlobalTheory.CompanionTheory.GE.ImageOpen

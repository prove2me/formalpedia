-- Prove2me | solution 1 for GlobalTheory.T.projective_modules_glue_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:37:53.154458+00:00
-- url     : https://prove2.me/submissions/f42757fa-2c62-4134-923e-ec7b9747c248

import Mathlib
import Definitions.hex_4f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModulesGlueCover
import Definitions.hex_f9.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModulesGlueCoverStatement
import Theorems.hex_1a.hex_f4.Thm_GlobalTheory_CompanionTheory_Ggeo_finite_projective_of_isLocalizedModule_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R E : Type) [CommRing R] [AddCommGroup E] [Module R E] (J : Type) [Finite J] (f : J → R), Ideal.span (Set.range f) = ⊤ →
  ∀ (F : J → Type) [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] [∀ i, Module (Localization.Away (f i)) (F i)]
    [∀ i, IsScalarTower R (Localization.Away (f i)) (F i)] [∀ i, Module.Finite (Localization.Away (f i)) (F i)]
    [∀ i, Module.Projective (Localization.Away (f i)) (F i)] (φ : ∀ i, E →ₗ[R] F i),
    (∀ i, IsLocalizedModule (Submonoid.powers (f i)) (φ i)) → Module.Finite R E ∧ Module.Projective R E := by
  first | exact @GlobalTheory.CompanionTheory.Ggeo.finite_projective_of_isLocalizedModule_cover | exact GlobalTheory.CompanionTheory.Ggeo.finite_projective_of_isLocalizedModule_cover | (intros; apply GlobalTheory.CompanionTheory.Ggeo.finite_projective_of_isLocalizedModule_cover <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | Theorems.hex_40.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_fromOfGlobalSections_toSpecBase
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.fromOfGlobalSections_toSpecBase
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:51:35.55621+00:00
-- url     : https://prove2.me/theorems/403b3ed6-aed5-5a4c-9571-f43e84f05d2c
-- title:
--   Proj Space: from Of Global Sections to Spec Base
-- statement:
--   The Proj Space construction uses the from Of Global Sections to Spec Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/SegreGlue.lean#L228-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/SegreGlue.lean#L228-L234

import Mathlib
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_b9.hex_e0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SegreGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A : Type u) [CommRing A] (n m : ℕ)
variable {n m}
variable {A}
variable (A)

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.fromOfGlobalSections_toSpecBase {N : ℕ} {O : Scheme.{u}}
    (φ : MvPolynomial (Fin (N + 1)) A →+* Γ(O, ⊤))
    (hφ : (HomogeneousIdeal.irrelevant (grading A N)).toIdeal.map φ = ⊤) :
    Proj.fromOfGlobalSections (grading A N) φ hφ ≫ toSpecBase A N =
      O.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ.comp C)) := by sorry

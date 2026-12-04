-- Prove2me | Theorems.hex_3d.hex_75.Thm_GroundTheory_Arith_SchemeCoh_exists_reesCech_addEquiv
-- name    : GroundTheory.Arith.SchemeCoh.exists_reesCech_addEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:38:08.263509+00:00
-- url     : https://prove2.me/theorems/3d751b2b-42ba-549f-85c4-ffd5888a9b3e
-- title:
--   Scheme Coh: exists rees Cech add Equiv
-- statement:
--   The Scheme Coh construction uses the exists rees Cech add Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesCech.lean#L81-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesCech.lean#L81-L100

import Mathlib
import Definitions.hex_48.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesNatural
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_84.hex_d0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesCech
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe w u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] (I : Ideal A) {X : Scheme.{u}} [X.Over (Spec (.of A))]
  (F : X.Modules)
variable {ι : Type w} (𝔘 : ι → X.Opens) (p : ℕ)
variable [IsNoetherianRing A] [IsProper (X ↘ Spec (.of A))] {F} (hF : IsCoherent F)
  (hU : iSup 𝔘 = ⊤) (hUaff : ∀ (m : ℕ) (t : Fin (m + 1) → ι), IsAffineOpen (⨅ a, 𝔘 (t a)))
omit [IsNoetherianRing A] [IsProper (X ↘ Spec (.of A))]
include hF hU hUaff

theorem GroundTheory.Arith.SchemeCoh.exists_reesCech_addEquiv :
    ∃ e : cechH (reesPre I F) 𝔘 p ≃+ Sheaf.H.{u} (modulesAb (reesSheaf I F)) p,
      ∀ (r : reesAlgebra I) x, e (cechHMap 𝔘 (modulesAbMap (reesMul I F r)).hom p x) = r • e x := by sorry

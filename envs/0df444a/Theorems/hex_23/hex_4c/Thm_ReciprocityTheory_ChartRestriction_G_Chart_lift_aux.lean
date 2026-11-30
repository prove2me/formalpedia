-- Prove2me | Theorems.hex_23.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_lift_aux
-- name    : ReciprocityTheory.ChartRestriction.G.Chart.lift_aux
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:03:05.398632+00:00
-- url     : https://prove2.me/theorems/234cec08-e6a0-5787-92d4-5fc4470a077e
-- title:
--   Chart: lift aux
-- statement:
--   The Chart construction uses the lift aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L106-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/Spread.lean#L106-L140

import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G]

theorem ReciprocityTheory.ChartRestriction.G.Chart.lift_aux {B S₁ S : Type} [CommRing B] [Algebra R B] (f : B) [CommRing S₁] [Algebra B S₁] [Algebra R S₁] [IsScalarTower R B S₁]
    [IsLocalization.Away f S₁] (g : R) [CommRing S] [Algebra S₁ S] [Algebra R S] [IsScalarTower R S₁ S]
    [IsLocalization.Away (algebraMap R S₁ g) S] {A : Type} [CommRing A] [Algebra R A] :
    (∀ φ₁ φ₂ : S →ₐ[R] A, φ₁.comp ((IsScalarTower.toAlgHom R S₁ S).comp (IsScalarTower.toAlgHom R B S₁)) =
      φ₂.comp ((IsScalarTower.toAlgHom R S₁ S).comp (IsScalarTower.toAlgHom R B S₁)) → φ₁ = φ₂) ∧
    ∀ φ : B →ₐ[R] A, IsUnit (φ f) → IsUnit (algebraMap R A g) →
      ∃ ψ : S →ₐ[R] A, ψ.comp ((IsScalarTower.toAlgHom R S₁ S).comp (IsScalarTower.toAlgHom R B S₁)) = φ := by sorry

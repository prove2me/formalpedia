-- Prove2me | Theorems.hex_08.hex_d3.Thm_GlobalTheory_GoodPoint_exists_gen_descend
-- name    : GlobalTheory.GoodPoint.exists_gen_descend
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:35:48.062787+00:00
-- url     : https://prove2.me/theorems/08d3660f-3913-5c82-8cc8-5cdf1f91d420
-- title:
--   Good Point: exists gen descend
-- statement:
--   The Good Point construction uses the exists gen descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/GoodPtOfIrredOfMulPull.lean#L57-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/GoodPtOfIrredOfMulPull.lean#L57-L100

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
variable {X Y W S₀ : Scheme.{0}} {L : LB W} {K : Type} [Fintype K]

theorem GlobalTheory.GoodPoint.exists_gen_descend (hL : L.IsLB) (π : X ⟶ Y) [Flat π] [Surjective π] {I : Type} (τ : I → (X ⟶ X))
    (hτ : ∀ i, τ i ≫ π = π)
    (hd : ∀ (U : Y.Opens) (f : Γ(X, π ⁻¹ᵁ U)),
      (∀ i (e : π ⁻¹ᵁ U ≤ τ i ⁻¹ᵁ (π ⁻¹ᵁ U)), ((τ i).appLE _ _ e).hom f = f) → ∃ g, (π.app U).hom g = f)
    (ψ : K → (Y ⟶ W)) (ε : K → ℤ) (u : LB.Gen (LB.LinComb L (fun k => π ≫ ψ k) ε)) (hu : u.IsGen)
    (hinv : ∀ i y J, Good L y J → val u (τ i) y J = val u (𝟙 X) y J) :
    ∃ t : LB.Gen (LB.LinComb L ψ ε), t.IsGen := by sorry

-- Prove2me | Theorems.hex_0d.hex_46.Thm_GlobalTheory_GtDescent_valR_transfer
-- name    : GlobalTheory.GtDescent.valR_transfer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:28:16.124225+00:00
-- url     : https://prove2.me/theorems/0d46290f-6bf3-4862-a7b9-bf9ccbfc8264
-- title:
--   Gt Descent: val R transfer
-- statement:
--   The Gt Descent construction uses the val R transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsAdicCompleteOfNe.lean#L74-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsAdicCompleteOfNe.lean#L74-L87

import Mathlib
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAdicCompleteOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GtDescent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {X Y Y' Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']

theorem GlobalTheory.GtDescent.valR_transfer {A : Type} [CommRing A] [IsLocalRing A] (hL : L.IsLB) {φ : K → (Y ⟶ X)} {φ' : K → (Y' ⟶ X)}
    {ε : K → ℤ} {t : LB.Gen (LB.LinComb L φ ε)}
    {t' : LB.Gen (LB.LinComb L φ' ε)} (ht : t.IsGen) (ht' : t'.IsGen) (r : Sp A ⟶ Y) (r' : Sp A ⟶ Y')
    (hr : ∀ k, r ≫ φ k = r' ≫ φ' k) (h : ∀ z J, Good L z J → val t r z J = val t' r' z J) {j : K → L.ι}
    (hj : ⊤ ≤ r ⁻¹ᵁ LB.wchart L φ j) :
    valR r (LB.wchart L φ j) (t.s j).val = valR r' (LB.wchart L φ' j) (t'.s j).val := by sorry

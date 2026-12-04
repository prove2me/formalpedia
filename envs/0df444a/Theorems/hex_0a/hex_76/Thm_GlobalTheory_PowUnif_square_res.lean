-- Prove2me | Theorems.hex_0a.hex_76.Thm_GlobalTheory_PowUnif_square_res
-- name    : GlobalTheory.PowUnif.square_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:36:14.842478+00:00
-- url     : https://prove2.me/theorems/0a76de45-1a16-5c20-a843-162a931b4af7
-- title:
--   Pow Unif: square res
-- statement:
--   The Pow Unif construction uses the square res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SquareRes.lean#L168-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SquareRes.lean#L168-L225

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_35.hex_63.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ChangeChart
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SquareRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PowUnif
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.BoxFamily GlobalTheory.UnifPullRig
variable {B B' G G' T T' S₀ : Scheme.{0}} {M : LB B} {M' : LB B'} {L : LB G} {j : ℕ}
  {pr : Fin j → (B' ⟶ B)} {prG : Fin j → (G' ⟶ G)} {p : T ⟶ B} {p' : T' ⟶ B'} {f : T ⟶ G} {f' : T' ⟶ G'}

theorem GlobalTheory.PowUnif.square_res (hM' : M'.IsLB)
    {w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))} {we : LB.Iso (L.pull f) (M.pull p)}
    {we' : LB.Iso ((LB.LinComb L prG (fun _ => 1)).pull f') (M'.pull p')} {h : Fin j → (T' ⟶ T)}
    (hwe : we'.IsGen) (Q : BoxSquare w we we' h) (jNM : Fin j → M.ι) (jM' : M'.ι) (jL' jNL : Fin j → L.ι)
    (V : T'.Opens) (h₁ : V ≤ p' ⁻¹ᵁ (LB.div (LB.LinComb M pr (fun _ => 1)) M').U (jNM, jM'))
    (h₂ : V ≤ (LB.div (M'.pull p') ((LB.LinComb L prG (fun _ => 1)).pull f')).U (fun _ => jM', fun _ => jL'))
    (h₃ : ∀ i, V ≤ h i ⁻¹ᵁ (LB.div (M.pull p) (L.pull f)).U (fun _ => jNM i, fun _ => jNL i))
    (h₄ : V ≤ f' ⁻¹ᵁ (LB.div (LB.LinComb L prG (fun _ => 1)) (LB.LinComb L prG (fun _ => 1))).U (jNL, jL')) :
    res h₁ (pullU p' _ (w.s (jNM, jM'))) * res h₂ (we'.s (fun _ => jM', fun _ => jL')) =
      (∏ i, res (h₃ i) (pullU (h i) _ (we.s (fun _ => jNM i, fun _ => jNL i)))) *
        res h₄ (pullU f' _ ((idIso (LB.LinComb L prG (fun _ => 1))).s (jNL, jL'))) := by sorry

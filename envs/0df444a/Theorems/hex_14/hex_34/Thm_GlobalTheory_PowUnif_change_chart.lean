-- Prove2me | Theorems.hex_14.hex_34.Thm_GlobalTheory_PowUnif_change_chart
-- name    : GlobalTheory.PowUnif.change_chart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:50:55.887483+00:00
-- url     : https://prove2.me/theorems/143456a0-15c8-5ef8-b31e-7fad8f22c8a9
-- title:
--   Pow Unif: change chart
-- statement:
--   The Pow Unif construction uses the change chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ChangeChart.lean#L105-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ChangeChart.lean#L105-L123

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_3f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BoxSymIsSymmetry
import Definitions.hex_35.hex_63.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ChangeChart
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
variable {B B' G G' T T' T₁ T₁' : Scheme.{0}} {M : LB B} {M' : LB B'} {L : LB G} {j : ℕ}
  {pr : Fin j → (B' ⟶ B)} {prG : Fin j → (G' ⟶ G)} {p : T ⟶ B} {p' : T' ⟶ B'} {f : T ⟶ G} {f' : T' ⟶ G'}

theorem GlobalTheory.PowUnif.change_chart (hM : M.IsLB) {we : LB.Iso (L.pull f) (M.pull p)} (hwe : we.IsGen) {K : Type} [Fintype K]
    {ε : K → ℤ} {Z Y : Scheme.{0}} (z : Z) (P : K → (Z ⟶ T)) {φ : K → (Y ⟶ G)} {t : LB.Gen (LB.LinComb L φ ε)}
    (ht : t.IsGen) (m : Z ⟶ Y) (c : ∀ k, P k ≫ f = m ≫ φ k) (jM : K → M.ι) (a b : K → L.ι)
    (hM' : ∀ k, p (P k z) ∈ M.U (jM k)) (ha : ∀ k, φ k (m z) ∈ L.U (a k)) (hb : ∀ k, φ k (m z) ∈ L.U (b k)) :
    (∏ k, Geo.Tor.gw we (P k) z (jM k) (fun _ => a k) ^ ε k) * gm m z (LB.wchart L φ a) (t.s a) =
      (∏ k, Geo.Tor.gw we (P k) z (jM k) (fun _ => b k) ^ ε k) * gm m z (LB.wchart L φ b) (t.s b) := by sorry

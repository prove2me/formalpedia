-- Prove2me | solution 1 for GlobalTheory.PowUnif.maps_box_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:32:21.903479+00:00
-- url     : https://prove2.me/submissions/03517733-b210-4228-8cc4-09b62b7d4de2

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
import Theorems.hex_5e.hex_ad.Thm_GlobalTheory_PowUnif_gm_box_pull
import Theorems.hex_82.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gm_linCombIso
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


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
namespace GlobalTheory.PowUnif
theorem _root_.solution (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) {K : Type} [Fintype K] {Y Y₀ Z : Scheme.{0}}
    {φ' : K → (Y ⟶ B')} {φ : Fin j → K → (Y₀ ⟶ B)} {ε : K → ℤ} {ρ : Fin j → (Y ⟶ Y₀)}
    (hψ : ∀ i a, φ' a ≫ pr i = ρ i ≫ φ i a) (t' : LB.Gen (LB.LinComb M' φ' ε)) (t : ∀ i, LB.Gen (LB.LinComb M (φ i) ε))
    (H : LB.Gen.Maps (LB.linCombIso w φ' ε) t'
      (GeneratorPullback.boxGen M pr φ' ε (fun i => GeneratorPullback.pullAlong M (pr i) (ρ i) (φ i) ε φ' (hψ i) (t i))))
    (r : Z ⟶ Y) (y : Z) {J J'} (hJ : Good M y J) (hJ' : Good M' y J') :
    (∏ a, om w y J J' (r ≫ φ' a) ^ ε a) * val t' r y J' = ∏ i, val (t i) (r ≫ ρ i) y J := by
  have m1 : r y ∈ LB.wchart (LB.LinComb M pr (fun _ => 1)) φ' (fun a i => J ((r ≫ φ' a) ≫ pr i)) :=
    Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun i => hJ ((r ≫ φ' a) ≫ pr i)
  have m2 : r y ∈ LB.wchart M' φ' (fun a => J' (r ≫ φ' a)) := hJ'.mem φ' r
  have e := congrArg (gm r y _) (H (fun a i => J ((r ≫ φ' a) ≫ pr i), fun a => J' (r ≫ φ' a)))
  dsimp only at e
  have m12 : r y ∈ (((M.LinComb pr fun _ => 1).LinComb φ' ε).U fun a i => J ((r ≫ φ' a) ≫ pr i)) ⊓
      (M'.LinComb φ' ε).U fun a => J' (r ≫ φ' a) := ⟨m1, m2⟩
  rw [map_mul, gm_res r y _ m12, gm_res r y _ m12] at e
  have e2 := (gm_box_pull M pr ρ hψ t r y _ m1).symm.trans
    (e.trans (congrArg (· * _) (gm_linCombIso w φ' ε r y _ _ m12)))
  rw [Finset.prod_congr rfl fun i _ => val_of (t i) (r ≫ ρ i) y J (fun k => J ((r ≫ φ' k) ≫ pr i))
    (fun k => congrArg J (by simp only [Category.assoc, hψ]))]
  exact e2.symm
end GlobalTheory.PowUnif

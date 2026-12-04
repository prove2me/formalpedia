-- Prove2me | solution 1 for GlobalTheory.PowUnif.corr_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:05:40.723592+00:00
-- url     : https://prove2.me/submissions/ad56dddb-cad9-4f5d-973f-a980856d3510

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
import Theorems.hex_fd.hex_88.Thm_GlobalTheory_PowUnif_maps_box_val
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_BoxFamily_exists_good_at
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
theorem _root_.solution (hM : M.IsLB) (hM' : M'.IsLB) (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) {K : Type} [Fintype K]
    {ε : K → ℤ} {φ₀ : Fin j → K → (T ⟶ B)} {φ₁ : Fin j → K → (T₁ ⟶ B)} {φ₀' : K → (T' ⟶ B')} {φ₁' : K → (T₁' ⟶ B')}
    {t₀ : ∀ i, LB.Gen (LB.LinComb M (φ₀ i) ε)} {t₁ : ∀ i, LB.Gen (LB.LinComb M (φ₁ i) ε)}
    {t₀' : LB.Gen (LB.LinComb M' φ₀' ε)} {t₁' : LB.Gen (LB.LinComb M' φ₁' ε)}
    {h₀ : Fin j → (T' ⟶ T)} {h₁ : Fin j → (T₁' ⟶ T₁)} {m : T ⟶ T₁} {m' : T' ⟶ T₁'} (hm : ∀ i, m' ≫ h₁ i = h₀ i ≫ m)
    (c₀ : ∀ i k, φ₀' k ≫ pr i = h₀ i ≫ φ₀ i k) (c₁ : ∀ i k, φ₁' k ≫ pr i = h₁ i ≫ φ₁ i k)
    (c' : ∀ k, m' ≫ φ₁' k = φ₀' k)
    (H₀ : LB.Gen.Maps (LB.linCombIso w φ₀' ε) t₀'
      (GeneratorPullback.boxGen M pr φ₀' ε (fun i => GeneratorPullback.pullAlong M (pr i) (h₀ i) (φ₀ i) ε φ₀' (c₀ i) (t₀ i))))
    (H₁ : LB.Gen.Maps (LB.linCombIso w φ₁' ε) t₁'
      (GeneratorPullback.boxGen M pr φ₁' ε (fun i => GeneratorPullback.pullAlong M (pr i) (h₁ i) (φ₁ i) ε φ₁' (c₁ i) (t₁ i))))
    (H : ∀ i, LB.Gen.Corr M _ _ _ _ (LB.pullGen M _ _ (t₁ i) m) (t₀ i)) :
    LB.Gen.Corr M' _ _ _ _ (LB.pullGen M' _ _ t₁' m') t₀' := by
  refine corr_of_val hM' fun y J' hJ' => ?_
  obtain ⟨J, hJ⟩ := exists_good_at hM y
  have A₁ := maps_box_val w c₁ t₁' t₁ H₁ m' y hJ hJ'
  have A₀ := maps_box_val w c₀ t₀' t₀ H₀ (𝟙 _) y hJ hJ'
  simp only [Category.id_comp, c', hm] at A₁ A₀
  have A₂ : ∏ i, val (t₁ i) (h₀ i ≫ m) y J = ∏ i, val (t₀ i) (h₀ i) y J :=
    Finset.prod_congr rfl fun i _ => (val_pull hJ (t₁ i) m (h₀ i)).symm.trans (val_corr hJ (H i) (h₀ i))
  rw [val_pull hJ' t₁' m' (𝟙 _), Category.id_comp]
  exact _root_.mul_left_cancel (A₁.trans (A₂.trans A₀.symm))
end GlobalTheory.PowUnif

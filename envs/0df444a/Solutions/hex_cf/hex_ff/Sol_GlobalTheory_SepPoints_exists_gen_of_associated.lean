-- Prove2me | solution 1 for GlobalTheory.SepPoints.exists_gen_of_associated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:58:59.574034+00:00
-- url     : https://prove2.me/submissions/3bfae875-35b4-4315-8294-5b82dd2d61ff

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_46.hex_90.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_87.hex_14.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueSecEqMulGen
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Theorems.hex_b6.hex_46.Thm_GlobalTheory_SepPoints_exists_quotient
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SepPoints
variable {X Y : Scheme.{0}}
namespace GlobalTheory.SepPoints
theorem _root_.solution {L : LB X} (hL : L.IsLB) (φ : Fin 2 → (Y ⟶ X))
    (s : LB.Sec (LB.LinComb L (fun _ : Fin 1 => φ 0) (fun _ => 1)))
    (s' : LB.Sec (LB.LinComb L (fun _ : Fin 1 => φ 1) (fun _ => 1)))
    (hreg : ∀ y J, Good L y J → IsLeftRegular (sval s' (𝟙 Y) y J))
    (hdvd : ∀ y J, Good L y J →
      sval s (𝟙 Y) y J ∣ sval s' (𝟙 Y) y J ∧ sval s' (𝟙 Y) y J ∣ sval s (𝟙 Y) y J) :
    ∃ t : LB.Gen (LB.LinComb L φ ![1, -1]), t.IsGen := by
  have hass : ∀ y J, Good L y J → Associated (sval s (𝟙 Y) y J) (sval s' (𝟙 Y) y J) := by
    intro y J hJ
    obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := hdvd y J hJ
    have e : w * u = 1 := hreg y J hJ (by
      show _ * _ = _ * _
      rw [← _root_.mul_assoc, ← hw, ← hu, _root_.mul_one])
    exact ⟨⟨u, w, (mul_comm _ _).trans e, e⟩, hu.symm⟩
  have l₀ : ∀ j : Fin 2 → L.ι, LB.wchart L φ j ≤ LB.wchart L (fun _ : Fin 1 => φ 0) (fun _ => j 0) :=
    fun j y hy => Set.mem_iInter.2 fun _ => Set.mem_iInter.1 hy 0
  have l₁ : ∀ j : Fin 2 → L.ι, LB.wchart L φ j ≤ LB.wchart L (fun _ : Fin 1 => φ 1) (fun _ => j 1) :=
    fun j y hy => Set.mem_iInter.2 fun _ => Set.mem_iInter.1 hy 1
  have loc : ∀ (j : Fin 2 → L.ι) (y : Y), y ∈ LB.wchart L φ j →
      IsLeftRegular (gs (𝟙 Y) y (LB.wchart L (fun _ : Fin 1 => φ 1) (fun _ => j 1)) (s'.f fun _ => j 1)) ∧
      Associated (gs (𝟙 Y) y (LB.wchart L (fun _ : Fin 1 => φ 1) (fun _ => j 1)) (s'.f fun _ => j 1))
        (gs (𝟙 Y) y (LB.wchart L (fun _ : Fin 1 => φ 0) (fun _ => j 0)) (s.f fun _ => j 0)) := by
    intro j y hy
    choose I hI using fun χ : Y ⟶ X => exists_chart hL (χ y)
    have e₀ := sec_trans s (𝟙 Y) y (l₀ j hy) (Good.mem hI _ (𝟙 Y))
    have e₁ := sec_trans s' (𝟙 Y) y (l₁ j hy) (Good.mem hI _ (𝟙 Y))
    rw [e₀, e₁]
    exact ⟨(Units.isRegular _).left.mul (hreg y I hI), (associated_unit_mul_left _ _ (Units.isUnit _)).trans
      ((hass y I hI).symm.trans (associated_unit_mul_left _ _ (Units.isUnit _)).symm)⟩
  choose q hq using fun j : Fin 2 → L.ι => exists_quotient (LB.wchart L φ j)
    ((Y.presheaf.map (homOfLE (l₀ j)).op).hom (s.f fun _ => j 0))
    ((Y.presheaf.map (homOfLE (l₁ j)).op).hom (s'.f fun _ => j 1))
    (fun y hy => (congrArg IsLeftRegular (gs_res (𝟙 Y) y (l₁ j) hy _)).mpr (loc j y hy).1)
    (fun y hy => (congrArg₂ (· ∣ ·) (gs_res (𝟙 Y) y (l₁ j) hy _)
      (gs_res (𝟙 Y) y (l₀ j) hy _)).mpr (loc j y hy).2.dvd)
  have hq' : ∀ (j : Fin 2 → L.ι) (y : Y), y ∈ LB.wchart L φ j →
      gs (𝟙 Y) y (LB.wchart L (fun _ : Fin 1 => φ 0) (fun _ => j 0)) (s.f fun _ => j 0) =
      gs (𝟙 Y) y (LB.wchart L (fun _ : Fin 1 => φ 1) (fun _ => j 1)) (s'.f fun _ => j 1) *
        gs (𝟙 Y) y (LB.wchart L φ j) (q j) := fun j y hy =>
    (gs_res (𝟙 Y) y (l₀ j) hy _).symm.trans ((hq j y hy).trans
      (congrArg₂ (· * ·) (gs_res (𝟙 Y) y (l₁ j) hy _) rfl))
  have hu : ∀ j, IsUnit (q j) := fun j => Y.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
    obtain ⟨u, hu⟩ := (loc j y hy).2
    have e := (loc j y hy).1 ((hq' j y hy).symm.trans hu.symm)
    exact (congrArg IsUnit ((gs_eq (𝟙 Y) y (LB.wchart L φ j) hy _).symm.trans e)).mpr (Units.isUnit _)
  refine ⟨⟨fun j => (hu j).unit⟩, fun i j => Units.ext (fn_ext fun y hy => ?_)⟩
  refine (gs_res (𝟙 Y) y inf_le_left hy (q i)).trans (Eq.trans ?_ ((gs_mul (𝟙 Y) y _ hy _ _).trans
    (congrArg₂ (· * ·) ((gs_unit (𝟙 Y) y _ hy _).trans
      (congrArg Units.val (gm_linComb L φ _ (𝟙 Y) y i j hy.1 hy.2)))
      (gs_res (𝟙 Y) y inf_le_right hy (q j)))).symm)
  apply (loc i y hy.1).1
  have e₀ := sec_trans s (𝟙 Y) y (l₀ i hy.1) (l₀ j hy.2)
  have e₁ := sec_trans s' (𝟙 Y) y (l₁ i hy.1) (l₁ j hy.2)
  refine ((hq' i y hy.1).symm.trans (e₀.trans (congrArg _ (hq' j y hy.2)))).trans
    (Eq.trans ?_ (congrArg₂ (· * ·) e₁.symm rfl))
  simp only [trF, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    zpow_one, zpow_neg, Units.val_mul]
  have alg : ∀ {R : Type} [CommRing R] (u w : Rˣ) (a b : R),
      u.val * (a * b) = w.val * a * (u.val * (w⁻¹).val * b) := fun u w a b => by
    linear_combination (-(u.val * a * b)) * w.mul_inv
  exact alg _ _ _ _
end GlobalTheory.SepPoints

-- Prove2me | solution 1 for GlobalTheory.MoveCalc.carry_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:23.789486+00:00
-- url     : https://prove2.me/submissions/e8626683-21a7-4b27-8513-0fef2ee8b84f

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Theorems.hex_a8.hex_bc.Thm_GlobalTheory_MoveCalc_mem_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MoveCalc
variable {X Y Y' Y'' : Scheme.{0}} {L : LB X} {F : X ⟶ X}
namespace GlobalTheory.MoveCalc
theorem _root_.solution (w : LB.Iso L (L.pull F)) {p : Y ⟶ X} {p' : Y' ⟶ X} {pm : Y ⟶ Y'} (hpm : pm ≫ p' = p ≫ F)
    (a : Fam L p) (a' : Fam L p') :
    (∀ (i j : L.ι) (W : Y.Opens), W = p ⁻¹ᵁ ((LB.div (L.pull F) L).U ((fun _ => i), j)) →
      ∀ (h₀ : W ≤ p ⁻¹ᵁ ((LB.div (L.pull F) L).U ((fun _ => i), j)))
        (h₁ : W ≤ pm ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => p') (fun _ => i))
        (h₂ : W ≤ LB.wchart L (fun _ : Fin 1 => p) (fun _ => j)),
      (pm.appLE (LB.wchart L (fun _ : Fin 1 => p') (fun _ => i)) W h₁).hom (a' (fun _ => i)) =
        (p.appLE ((LB.div (L.pull F) L).U ((fun _ => i), j)) W h₀).hom (Units.val (w.s ((fun _ => i), j))) *
          (Y.presheaf.map (homOfLE h₂).op).hom (a (fun _ => j))) ↔ Carry w pm a a' := by
  have key : ∀ (i j : L.ι) (W : Y.Opens) (h₀ : W ≤ p ⁻¹ᵁ ((LB.div (L.pull F) L).U ((fun _ => i), j)))
      (h₂ : W ≤ LB.wchart L (fun _ : Fin 1 => p) (fun _ => j)) (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z), r z ∈ W →
      gs r z W ((p.appLE ((LB.div (L.pull F) L).U ((fun _ => i), j)) W h₀).hom (Units.val (w.s ((fun _ => i), j))) *
          (Y.presheaf.map (homOfLE h₂).op).hom (a (fun _ => j))) =
        (gw w (r ≫ p) z i j).val * gs r z _ (a fun _ => j) := fun i j W h₀ h₂ Z r z hz =>
    (gs_mul r z W hz _ _).trans (congrArg₂ (· * ·)
      ((gs_appLE p _ W h₀ r z hz _).trans (gs_unit (r ≫ p) z _ (h₀ hz) _)) (gs_res r z h₂ hz _))
  constructor
  · intro h Z r z i j hi hj
    have hz : r z ∈ p ⁻¹ᵁ ((LB.div (L.pull F) L).U ((fun _ => i), j)) := ⟨mem_pull.2 hi, hj⟩
    have m₁ : p ⁻¹ᵁ ((LB.div (L.pull F) L).U ((fun _ => i), j)) ≤
        pm ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => p') (fun _ => i) := fun y hy => mem_chart.2 (by
      have h' : (p ≫ F) y ∈ L.U i := mem_pull.1 hy.1
      rw [← hpm] at h'
      exact h')
    have m₂ : p ⁻¹ᵁ ((LB.div (L.pull F) L).U ((fun _ => i), j)) ≤
        LB.wchart L (fun _ : Fin 1 => p) (fun _ => j) := fun y hy => mem_chart.2 hy.2
    exact (gs_appLE pm _ _ m₁ r z hz _).symm.trans
      ((congrArg (gs r z _) (h i j _ rfl le_rfl m₁ m₂)).trans (key i j _ le_rfl m₂ Z r z hz))
  · intro h i j W _ h₀ h₁ h₂
    refine fn_ext fun y hy => ?_
    exact (gs_appLE pm _ W h₁ (𝟙 Y) y hy _).trans ((h Y (𝟙 Y) y i j (mem_pull.1 (h₀ hy).1) (h₀ hy).2).trans
      (key i j W h₀ h₂ Y (𝟙 Y) y hy).symm)
end GlobalTheory.MoveCalc

-- Prove2me | solution 1 for GlobalTheory.OverMove.gw_eq_of_pmaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:18:55.254949+00:00
-- url     : https://prove2.me/submissions/89b7c7ee-296b-456b-bb62-34436583b7c4

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_fc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SabMapEqOfLevelEq
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
import Theorems.hex_4f.hex_84.Thm_GlobalTheory_gen_eq_of_eq_along_section
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.OverMove
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'}
namespace GlobalTheory.OverMove
theorem _root_.solution {S S₀ : Scheme.{0}} (hL : L.IsLB) (hL' : L'.IsLB) (p : X' ⟶ S) (e : S ⟶ X') (he : e ≫ p = 𝟙 _)
    (hp : Function.Surjective p.appTop.hom) {F₁ F₂ : X' ⟶ X} (hF : F₁ = F₂)
    {w₁ : LB.Iso L' (L.pull F₁)} {w₂ : LB.Iso L' (L.pull F₂)} (g₁ : PGen w₁) (g₂ : PGen w₂) {e₀ : S₀ ⟶ X}
    {a : LB.Gen (L'.pull e)} {t : LB.Gen (L.pull e₀)} {h₁ h₂ : S ⟶ S₀} (hh : h₁ = h₂)
    (m₁ : PMaps w₁ (K := PUnit) (fun _ => e) (fun _ => e₀) (fun _ => 1) a t h₁)
    (m₂ : PMaps w₂ (K := PUnit) (fun _ => e) (fun _ => e₀) (fun _ => 1) a t h₂)
    {Z : Scheme.{0}} (f : Z ⟶ X') (z : Z) (j : L.ι) (k : L'.ι) : gw w₁ f z j k = gw w₂ f z j k := by
  subst hF hh
  have : w₁ = w₂ := by
    refine gen_eq_of_eq_along_section (fun y => ?_) p e he hp ((isGen_iff _).2 g₁) ((isGen_iff _).2 g₂) ?_
    · obtain ⟨i, hi⟩ := exists_chart hL' y
      obtain ⟨j, hj⟩ := exists_chart hL (F₁ y)
      exact ⟨(fun _ => j, i), mem_pull.2 hj, hi⟩
    · rintro s ⟨J, i⟩ ⟨hj, hi⟩
      have k₁ := m₁ S (𝟙 S) s J (fun _ => i) (fun _ => mem_pull.1 hj) (fun _ => hi)
      have k₂ := m₂ S (𝟙 S) s J (fun _ => i) (fun _ => mem_pull.1 hj) (fun _ => hi)
      have k₃ := mul_right_cancel (k₁.symm.trans k₂)
      rw [Fintype.prod_unique, Fintype.prod_unique, zpow_one, zpow_one, Category.id_comp] at k₃
      exact k₃
  rw [this]
end GlobalTheory.OverMove

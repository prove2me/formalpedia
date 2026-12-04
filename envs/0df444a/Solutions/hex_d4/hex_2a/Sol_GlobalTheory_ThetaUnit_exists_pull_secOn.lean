-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.exists_pull_secOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:33:42.322349+00:00
-- url     : https://prove2.me/submissions/1d25dd5c-0e45-4a48-890c-944ecde5e98d

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_f6.hex_a7.Thm_GlobalTheory_ThetaUnit_mem_chart_one
import Theorems.hex_5a.hex_76.Thm_GlobalTheory_ThetaUnit_exists_powerSection_of_chartFunctions
import Theorems.hex_4b.hex_35.Thm_GlobalTheory_ThetaUnit_mem_basicOpen_iff_gs
import Theorems.hex_06.hex_3c.Thm_GlobalTheory_ThetaUnit_gs_secOn
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_67.hex_7c.Thm_GlobalTheory_ThetaUnit_isUnit_gs_iff
import Theorems.hex_09.hex_d5.Thm_GlobalTheory_secIsMul_gs
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_f2.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_down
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace GlobalTheory.ThetaUnit
theorem _root_.solution {w : LB.Iso L' (L.pull F)} (hw : w.IsGen) (hL : L.IsLB) (hL' : L'.IsLB) {V : X.Opens}
    (hV : ∀ y, F y ∈ V) {s : ∀ j, Γ(X, V ⊓ L.U j)} (hs : s ∈ secOn L V) : ∃ t : H0 L' 1,
    (∀ y, y ∈ nonzeroLocus t ↔ ∃ j, F y ∈ X.basicOpen (s j)) ∧
    ∀ (R : Type) [CommRing R] (p : X' ⟶ Sp R) (r : R) (σ : H0 L' 1), PullsToMul p F w V s r σ ↔ SecIsMul p r t σ := by
  have le : ∀ j, F ⁻¹ᵁ L.U j ≤ F ⁻¹ᵁ (V ⊓ L.U j) := fun j x hx => ⟨hV x, hx⟩
  have ev : ∀ y j, F y ∈ L.U j → gs (𝟙 _) y _ ((F.appLE _ _ (le j)).hom (s j)) = gs F y _ (s j) :=
    fun y j h => (gs_appLE F _ _ (le j) (𝟙 _) y h _).trans (by rw [Category.id_comp])
  obtain ⟨t₀, ht₀⟩ := sec_down ((isGen_iff w).1 hw) hL hL' (fun j => (F.appLE _ _ (le j)).hom (s j))
    fun y j j' h h' => (ev y j h).trans ((gs_secOn hs F y (hV y) h h').trans (congrArg _ (ev y j' h').symm))
  obtain ⟨t, ht⟩ := exists_powerSection_of_chartFunctions t₀
  have key : ∀ y j k, F y ∈ L.U j → y ∈ L'.U k → gs F y _ (s j) = (Geo.Tor.gw w (𝟙 _) y j k).val *
      gs (𝟙 X') y (LB.wchart L' (fun _ : Fin 1 => 𝟙 X') (fun _ => k)) (t.f fun _ => k) := fun y j k hj hk =>
    (ev y j hj).symm.trans ((ht₀ _ (𝟙 _) y j k hj hk).trans (congrArg _ (ht _ (𝟙 _) y k hk).symm))
  have ev₂ : ∀ (R : Type) [CommRing R] (p : X' ⟶ Sp R) (r : R) (σ : H0 L' 1) (j : L.ι) (k : L'.ι) (W : X'.Opens)
      (h₁ : W ≤ F ⁻¹ᵁ (V ⊓ L.U j)) (h₂ : W ≤ (LB.div (L.pull F) L').U (fun _ => j, k))
      (h₃ : W ≤ LB.wchart L' (fun _ : Fin 1 => 𝟙 X') (fun _ => k)) (y : X'), y ∈ W →
      gs (𝟙 _) y W ((F.appLE _ _ h₁).hom (s j)) = gs F y _ (s j) ∧
      gs (𝟙 _) y W (resG _ h₂ (w.s (fun _ => j, k)).val * constFn p W r * resG _ h₃ (σ.f (fun _ => k))) =
        (Geo.Tor.gw w (𝟙 _) y j k).val * (cst (𝟙 _ ≫ p) y r *
          gs (𝟙 X') y (LB.wchart L' (fun _ : Fin 1 => 𝟙 X') (fun _ => k)) (σ.f fun _ => k)) :=
    fun R _ p r σ j k W h₁ h₂ h₃ y hy => ⟨(gs_appLE F _ _ h₁ (𝟙 _) y hy _).trans (by rw [Category.id_comp]),
      ((gs_mul (𝟙 _) y W hy _ _).trans (congrArg₂ (· * ·) ((gs_mul (𝟙 _) y W hy _ _).trans (congrArg₂ (· * ·)
        ((gs_res (𝟙 _) y h₂ hy _).trans (gs_unit (𝟙 _) y _ (h₂ hy) _)) (gs_constFn p W (𝟙 _) y hy r)))
        (gs_res (𝟙 _) y h₃ hy _))).trans (_root_.mul_assoc _ _ _)⟩
  refine ⟨t, fun y => ⟨fun h => ?_, fun ⟨j, h⟩ => ?_⟩, fun R _ p r σ => ⟨fun h k => ?_, fun h j k W h₁ h₂ h₃ => ?_⟩⟩
  · obtain ⟨k, hk, hu⟩ := (SectionBaseChange.mem_nonzeroLocus t _).1 h
    obtain ⟨k, rfl⟩ : ∃ k', k = fun _ => k' := ⟨k 0, funext fun i => congrArg k (Subsingleton.elim i 0)⟩
    obtain ⟨j, hj⟩ := exists_chart hL (F y)
    have hj' : F y ∈ V ⊓ L.U j := ⟨hV y, hj⟩
    refine ⟨j, (mem_basicOpen_iff_gs _ hj').2 ((isUnit_gs_iff F y _ hj' _).1 ?_)⟩
    rw [key y j k hj (Set.mem_iInter.1 hk 0)]
    exact (Units.isUnit _).mul hu
  · have hj : F y ∈ V ⊓ L.U j := X.basicOpen_le _ h
    obtain ⟨k, hk⟩ := exists_chart hL' y
    have hu := (isUnit_gs_iff F y _ hj _).2 ((mem_basicOpen_iff_gs _ hj).1 h)
    rw [key y j k hj.2 hk] at hu
    exact (SectionBaseChange.mem_nonzeroLocus t _).2 ⟨fun _ => k, mem_chart_one (𝟙 _) y hk,
      isUnit_of_mul_isUnit_right hu⟩
  · obtain ⟨k, rfl⟩ : ∃ k', k = fun _ => k' := ⟨k 0, funext fun i => congrArg k (Subsingleton.elim i 0)⟩
    refine fn_ext fun y hy => ?_
    obtain ⟨j, hj⟩ := exists_chart hL (F y)
    have hk : y ∈ L'.U k := Set.mem_iInter.1 hy 0
    obtain ⟨a₁, a₂⟩ := ev₂ R p r σ j k ((L.pull F).U (fun _ => j) ⊓ L'.U k) (fun z hz => ⟨hV z, mem_pull.1 hz.1⟩) le_rfl
      (fun z hz => mem_chart_one (𝟙 _) z hz.2) y ⟨mem_pull.2 hj, hk⟩
    have e := (key y j k hj hk).symm.trans (a₁.symm.trans ((congrArg _ (h j k _ _ _ _)).trans a₂))
    exact ((Units.mul_right_inj _).1 e).trans (Eq.symm ((gs_mul (𝟙 X') y _ hy _ _).trans
      (congrArg₂ (· * ·) (gs_constFn p _ (𝟙 X') y hy r) rfl)))
  · refine fn_ext fun y hy => ?_
    obtain ⟨a₁, a₂⟩ := ev₂ R p r σ j k W h₁ h₂ h₃ y hy
    exact a₁.trans ((key y j k (h₁ hy).2 (h₂ hy).2).trans
      ((congrArg _ (secIsMul_gs h (𝟙 X') y _ (h₃ hy))).trans a₂.symm))
end GlobalTheory.ThetaUnit

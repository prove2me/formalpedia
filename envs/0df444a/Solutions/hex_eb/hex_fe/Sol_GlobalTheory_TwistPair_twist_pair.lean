-- Prove2me | solution 1 for GlobalTheory.TwistPair.twist_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:38:11.347438+00:00
-- url     : https://prove2.me/submissions/5baeb2bd-292e-4e79-b542-dd4cca44e781

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_17.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SerreVanishingVeryAmpleStatement
import Definitions.hex_db.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfLeChart
import Definitions.hex_a2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsH1VanishesGeneratedPullbackPowTensorDual
import Theorems.hex_d4.hex_43.Thm_GlobalTheory_TwistPair_firstCohomologyVanishes_of_refines
import Theorems.hex_39.hex_fd.Thm_GlobalTheory_TwistPair_nonzeroLocus_le_secRefine
import Theorems.hex_d0.hex_a6.Thm_GlobalTheory_TwistPair_gm_tw
import Theorems.hex_4b.hex_e8.Thm_GlobalTheory_TwistPair_gm_pair
import Theorems.hex_88.hex_35.Thm_GlobalTheory_T_serre_vanishing_very_ample
import Theorems.hex_6e.hex_cf.Thm_GlobalTheory_TwistGen_twist_generated
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TwistPair
variable {X W W₁ : Scheme.{0}}
namespace GlobalTheory.TwistPair
theorem _root_.solution : ∀ (S : Type) [CommRing S] [IsNoetherianRing S] (W X : Scheme.{0}) (f : W ⟶ Spec (CommRingCat.of S)) (H : LB X) (a b : W ⟶ X) (n : ℕ) (s : Fin (n + 1) → LB.Sec (H.pull a)), H.IsLB → VeryAmpleBy f (H.pull a) s → ∃ t₀ : ℤ, ∀ t, t₀ ≤ t → (∀ (W₁ : Scheme.{0}) (σ : W ⟶ W₁) (a₁ b₁ : W₁ ⟶ X), σ ≫ a₁ = a → σ ≫ b₁ = b → FirstCohomologyVanishes ((LB.LinComb H (K := Fin 2) ![a₁, b₁] ![t, -1]).pull σ)) ∧ ∃ (m : ℕ) (u : Fin (m + 1) → LB.Sec (LB.LinComb H (K := Fin 2) ![a, b] ![t, -1])), ⨆ i, nonzeroLocus (u i) = ⊤ := by
  intro S _ _ W X f H a b n s hH hs
  have hM : (LB.LinComb H (K := PUnit) (fun _ => b) (fun _ => -1)).IsLB := LB.isLB_linComb hH _ _
  have hA : (H.pull a).IsLB := LB.isLB_pull hH a
  obtain ⟨t₁, h₁⟩ := GlobalTheory.T.serre_vanishing_very_ample.1 S W f _ n s hA hs _ hM
  obtain ⟨t₂, h₂⟩ := GlobalTheory.TwistGen.twist_generated S W f _ n s hA hs _ hM
  refine ⟨max t₁ t₂, fun t ht => ⟨?_, ?_⟩⟩
  · rintro W₁ σ a₁ b₁ rfl rfl
    have le : ∀ J : PUnit → Fin 2 → H.ι, ((LB.LinComb H (K := Fin 2) ![a₁, b₁] ![t, -1]).pull σ).U J ≤
        (tw (LB.LinComb H (K := PUnit) (fun _ => σ ≫ b₁) (fun _ => -1)) (H.pull (σ ≫ a₁)) t).U
          (fun _ => J PUnit.unit 1, fun _ => J PUnit.unit 0) := fun J y hy =>
      ⟨Set.mem_iInter.2 fun _ => Set.mem_iInter.1 (mem_pull.1 hy) 1,
        Set.mem_iInter.2 fun _ => Set.mem_iInter.1 (mem_pull.1 hy) 0⟩
    refine firstCohomologyVanishes_of_refines (M := (LB.LinComb H (K := Fin 2) ![a₁, b₁] ![t, -1]).pull σ) _ le
      (fun J J' => unit_ext fun y hy => ?_) (h₁ t (le_of_max_le_left ht))
    have p := mem_pull.1 hy.1
    have p' := mem_pull.1 hy.2
    refine (gm_pull_g _ σ (𝟙 W) y J J' hy.1 hy.2).trans (Eq.trans ?_ (gm_res (𝟙 W) y _ hy _).symm)
    rw [Category.id_comp]
    exact (gm_pair H a₁ b₁ t σ y _ _ p p').trans (gm_tw H (σ ≫ a₁) (σ ≫ b₁) t y _ _ _ _
      (Set.mem_iInter.1 p 0) (Set.mem_iInter.1 p 1) (Set.mem_iInter.1 p' 0) (Set.mem_iInter.1 p' 1)).symm
  · obtain ⟨m, u, hu⟩ := h₂ t (le_of_max_le_right ht)
    have le : ∀ J : Fin 2 → H.ι, (LB.LinComb H (K := Fin 2) ![a, b] ![t, -1]).U J ≤
        (tw (LB.LinComb H (K := PUnit) (fun _ => b) (fun _ => -1)) (H.pull a) t).U
          (fun _ => J 1, fun _ => J 0) := fun J y hy =>
      ⟨Set.mem_iInter.2 fun _ => Set.mem_iInter.1 hy 1,
        Set.mem_iInter.2 fun _ => Set.mem_iInter.1 hy 0⟩
    have hg : ∀ J J' : Fin 2 → H.ι, (LB.LinComb H (K := Fin 2) ![a, b] ![t, -1]).g J J' =
        res (inf_le_inf (le J) (le J'))
          ((tw (LB.LinComb H (K := PUnit) (fun _ => b) (fun _ => -1)) (H.pull a) t).g
            (fun _ => J 1, fun _ => J 0) (fun _ => J' 1, fun _ => J' 0)) := fun J J' =>
      unit_ext fun y hy => by
        refine (gm_pair H a b t (𝟙 W) y _ _ hy.1 hy.2).trans (Eq.trans ?_ (gm_res (𝟙 W) y _ hy _).symm)
        rw [Category.id_comp, Category.id_comp]
        exact (gm_tw H a b t y _ _ _ _ (Set.mem_iInter.1 hy.1 0) (Set.mem_iInter.1 hy.1 1)
          (Set.mem_iInter.1 hy.2 0) (Set.mem_iInter.1 hy.2 1)).symm
    refine ⟨m, fun i => secRefine (M := LB.LinComb H (K := Fin 2) ![a, b] ![t, -1]) _ le hg (u i),
      top_unique ?_⟩
    rw [← hu]
    exact iSup_mono fun i => nonzeroLocus_le_secRefine _ le hg (LB.isLB_linComb hH _ _) (u i)
end GlobalTheory.TwistPair

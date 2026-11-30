-- Prove2me | solution 1 for GlobalTheory.DescendedPrincipal.exists_gen_mul_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:40:19.639039+00:00
-- url     : https://prove2.me/submissions/36981f57-0505-4c3d-a8e4-e1f835daaf02

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_bd.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_trF_trans
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DescendedPrincipal
open CommutatorPairing
variable {X Y : Scheme.{0}} {N N' : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
namespace GlobalTheory.DescendedPrincipal
theorem _root_.solution (hN : N.IsLB) (hN' : N'.IsLB) (u' : LB.Gen (LB.LinComb N' φ ε)) (hu' : u'.IsGen)
    (q : LB.Gen (LB.LinComb (LB.div N N') φ ε)) (hq : q.IsGen) :
    ∃ u : LB.Gen (LB.LinComb N φ ε), u.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J J'), Good N z J →
      Good N' z J' → val u r z J = val u' r z J' * val (L := LB.div N N') q r z (fun χ => (J χ, J' χ)) := by
  let O : (K → N.ι) → (K → N'.ι) → Y.Opens := fun j j' => LB.wchart N φ j ⊓ LB.wchart N' φ j'
  have le : ∀ j j', O j j' ≤ LB.wchart (LB.div N N') φ (fun k => (j k, j' k)) := fun j j' y hy =>
    Set.mem_iInter.2 fun k => ⟨Set.mem_iInter.1 hy.1 k, Set.mem_iInter.1 hy.2 k⟩
  let v : ∀ j j', Γ(Y, O j j')ˣ := fun j j' =>
    res (inf_le_right : O j j' ≤ _) (u'.s j') * res (le j j') (q.s fun k => (j k, j' k))
  have germ : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) j j', r z ∈ O j j' → gm r z (O j j') (v j j') =
      gm r z (LB.wchart N' φ j') (u'.s j') *
        gm r z (LB.wchart (LB.div N N') φ fun k => (j k, j' k)) (q.s fun k => (j k, j' k)) :=
    fun Z r z j j' hz => (map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res r z _ hz _) (gm_res r z _ hz _))
  have tr : ∀ (y : Y) j j' i i', y ∈ O j j' → y ∈ O i i' → gm (𝟙 Y) y (O j j') (v j j') =
      trF φ ε (𝟙 Y) y j i * gm (𝟙 Y) y (O i i') (v i i') := fun y j j' i i' h h' => by
    rw [germ _ _ y j j' h, germ _ _ y i i' h', gen_trans hu' (𝟙 Y) y h.2 h'.2,
      gen_trans (L := LB.div N N') hq (𝟙 Y) y (le _ _ h) (le _ _ h'), trF_div (𝟙 Y) y (le _ _ h) (le _ _ h')]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  have memO : ∀ y : Y, ∃ j', y ∈ LB.wchart N' φ j' := fun y => by
    choose p hp using fun k => exists_chart hN' (φ k y)
    exact ⟨p, Set.mem_iInter.2 hp⟩
  have glue : ∀ j, ∃ s : Γ(Y, LB.wchart N φ j)ˣ, ∀ j', res (inf_le_left : O j j' ≤ _) s = v j j' := fun j => by
    refine glue_unit _ (O j) (fun p => inf_le_left) (fun y hy => ?_) (v j) fun p p' y hy => ?_
    · obtain ⟨p, hp⟩ := memO y
      exact Opens.mem_iSup.2 ⟨p, hy, hp⟩
    · rw [tr y j p j p' hy.1 hy.2, mul_eq_left.1 (trF_trans hN φ ε (𝟙 Y) y hy.1.1 hy.1.1 hy.1.1), _root_.one_mul]
  choose s hs using glue
  have vals : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) j j', r z ∈ O j j' →
      gm r z (LB.wchart N φ j) (s j) = gm r z (O j j') (v j j') := fun Z r z j j' hz => by
    rw [← gm_res r z (inf_le_left : O j j' ≤ _) hz, hs]
  refine ⟨⟨s⟩, fun j i => unit_ext fun y hy => ?_, fun Z r z J J' hJ hJ' => ?_⟩
  · obtain ⟨p, hp⟩ := memO y
    exact ((gm_res _ y _ hy _).trans ((vals _ (𝟙 Y) y j p ⟨hy.1, hp⟩).trans (tr y j p i p ⟨hy.1, hp⟩ ⟨hy.2, hp⟩))).trans
      ((map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_linComb N φ ε (𝟙 Y) y j i hy.1 hy.2)
        ((gm_res _ y _ hy _).trans (vals _ (𝟙 Y) y i p ⟨hy.2, hp⟩)))).symm
  · have m : r z ∈ O (fun k => J (r ≫ φ k)) (fun k => J' (r ≫ φ k)) := ⟨hJ.mem φ r, hJ'.mem φ r⟩
    exact (vals Z r z _ _ m).trans (germ Z r z _ _ m)
end GlobalTheory.DescendedPrincipal

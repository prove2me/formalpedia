-- Prove2me | solution 1 for GlobalTheory.TorusQuotientGlue.basicOpen_le_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:41:37.063824+00:00
-- url     : https://prove2.me/submissions/c7c43f29-acd2-44cf-a56b-5b49f1c48579

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGroupQuotientPullback
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusQuotientSchemeOverNilpotentThickening
import Definitions.hex_e9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyTrivialTorusQuotientFlatSurjectiveCosetsStatement
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCover
import Theorems.hex_99.hex_c4.Thm_GlobalTheory_TorusQuotientGlue_mem_of_act_mem
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_0c.hex_2c.Thm_GlobalTheory_TorusGrading_eq_zero_of_sum_chV
import Theorems.hex_81.hex_e7.Thm_GlobalTheory_TorusGrading_top_le_act
import Theorems.hex_d2.hex_a9.Thm_GlobalTheory_TorusGrading_top_le_comp_left
import Theorems.hex_1c.hex_24.Thm_GlobalTheory_TorusGrading_val_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ee.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_H1_torus_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Opposite
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.TorusQuotientGlue
open GlobalTheory.UU GlobalTheory.TorusGrading GlobalTheory.TorusQuotientLift GlobalTheory.AffineThickening
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] {i : splitTorus S X ⟶ G}
namespace GlobalTheory.TorusQuotientGlue
theorem _root_.solution [Module.Free ℤ X] [Module.Finite ℤ X] [IsMonHom i] {V W : G.left.Opens}
    (hV : (snd (splitTorus S X) G).left ⁻¹ᵁ V ≤ ((fst (splitTorus S X) G ≫ i) * snd (splitTorus S X) G).left ⁻¹ᵁ V)
    (hW : (snd (splitTorus S X) G).left ⁻¹ᵁ W ≤ ((fst (splitTorus S X) G ≫ i) * snd (splitTorus S X) G).left ⁻¹ᵁ W)
    {s : Finset X} {a : X → Γ(G.left, V)} (ha : ∀ χ, IsWt i V (a χ) χ)
    (hs : G.left.basicOpen (∑ χ ∈ s, a χ) ≤ W) {χ : X} (hχ : χ ∈ s) : G.left.basicOpen (a χ) ≤ W := by
  intro y hy
  by_contra hyW
  let Z : Over S := Over.mk (G.left.fromSpecResidueField y ≫ G.hom)
  let g₀ : Z ⟶ G := Over.homMk (G.left.fromSpecResidueField y) rfl
  have hg : ∀ z, g₀.left z = y := fun z => G.left.fromSpecResidueField_apply y z
  have h₀ : ⊤ ≤ g₀.left ⁻¹ᵁ V := fun z _ => by
    change g₀.left z ∈ V
    rw [hg]; exact G.left.basicOpen_le _ hy
  have hr : IsReduced (splitTorus S X ⊗ Z).left := by
    have : IsReduced Z.left := inferInstanceAs (IsReduced (Spec _))
    have : Smooth (snd (splitTorus S X) Z).left :=
      smooth_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) (H1.torus_dim S X).smooth
    exact GlobalTheory.isReduced_of_smooth_of_isReduced (snd (splitTorus S X) Z).left
  have key : (g₀.left.appLE V ⊤ h₀).hom (a χ) = 0 := by
    refine eq_zero_of_sum_chV Z s (fun χ => (g₀.left.appLE V ⊤ h₀).hom (a χ)) ?_ χ hχ
    generalize fst (splitTorus S X) Z = p
    generalize snd (splitTorus S X) Z = q
    have k := top_le_comp_left q h₀
    have : (((p ≫ i) * (q ≫ g₀)).left.appLE V ⊤ (top_le_act hV p k)).hom (∑ χ ∈ s, a χ) = 0 := by
      rw [← basicOpen_eq_bot_iff, eq_bot_iff, Scheme.basicOpen_appLE]
      intro z hz
      have h₁ : (q ≫ g₀).left z ∈ W := mem_of_act_mem hW p (q ≫ g₀) (hs hz.2)
      rw [Over.comp_left, Scheme.Hom.comp_apply, hg] at h₁
      exact hyW h₁
    rw [map_sum] at this
    refine Eq.trans (Finset.sum_congr rfl fun χ _ => ?_) this
    rw [ha χ _ p (q ≫ g₀) _ k, ← chV_val, val_comp q h₀ k]
  have h₂ := congrArg Z.left.basicOpen key
  rw [Scheme.basicOpen_appLE, Scheme.basicOpen_zero] at h₂
  obtain ⟨z⟩ : Nonempty Z.left := inferInstanceAs (Nonempty (Spec _))
  exact h₂.le (x := z) ⟨trivial, by
    change g₀.left z ∈ G.left.basicOpen (a χ)
    rw [hg]; exact hy⟩
end GlobalTheory.TorusQuotientGlue

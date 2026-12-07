-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.SequenceOfBlowupsPullback.iteratedStrictTransform_eq_comap_lastMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:47:03.503721+00:00
-- url     : https://prove2.me/submissions/1a4689a0-1147-445b-8a53-bd728d209e41

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_34.hex_e1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransformOffCenter
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_5b.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformFlatBaseChange
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_37.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_SequenceOfBlowupsPullback
import Definitions.hex_b8.hex_34.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MapToEarlierScheme
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_ad.hex_15.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_BoundaryRelabeling
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_b7.hex_af.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_LevelwiseIso
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_ba.hex_14.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_IteratedStrictTransformPullback
import Theorems.hex_45.hex_18.Thm_FunctorialResolution_EmbeddedResolution_MarkedBlowupSequenceData_toMarkedSequence_blowupMorphism
import Theorems.hex_7f.hex_bc.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowupsPullback_comap_center_mapToEarlierScheme_eq_top_of_unmatched
import Theorems.hex_88.hex_3d.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowupsPullback_flat_map
import Theorems.hex_3e.hex_b8.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowupsPullback_index_le_length
import Theorems.hex_16.hex_5e.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowupsPullback_index_ne_of_index_lt_of_lt_index_succ
import Theorems.hex_f1.hex_3b.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowupsPullback_index_ne_of_lt_index_zero
import Theorems.hex_5e.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowupsPullback_isPullback_blowupMorphism
import Theorems.hex_59.hex_59.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowupsPullback_mapToEarlierScheme_eq_comp_blowupMorphism
import Theorems.hex_4b.hex_91.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowupsPullback_mapToEarlierScheme_index
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_isBlowupAlongIdealSheaf_blowupMorphism
import Theorems.hex_3f.hex_3b.Thm_FunctorialResolution_EmbeddedResolution_StrictPullbackBlowupSeq_flat_map
import Theorems.hex_31.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_comap_strictTransform_of_flat_of_isLocallyNoetherian
import Theorems.hex_86.hex_a9.Thm_FunctorialResolution_EmbeddedResolution_strictTransform_comap_of_comap_center_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u
open CategoryTheory AlgebraicGeometry
namespace FunctorialResolution.EmbeddedResolution
private theorem comap_eqToHom_of_eq {F : ℕ → Scheme.{u}} (K : ∀ i : ℕ, (F i).IdealSheafData)
    {a b : ℕ} (h : a = b) : (K b).comap (eqToHom (congrArg F h)) = K a := by
  subst h
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
private theorem eq_comap_mapToEarlierScheme_succ_of_index_ne {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : SequenceOfBlowups X'}
    {t : SequenceOfBlowups X} (c : SequenceOfBlowupsPullback φ t' t)
    (K : ∀ i : ℕ, (t.schemeAt i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.schemeAt i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = Blowup.strictTransform (t.transitionMapSucc i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i < c.idx j)
    (hmiss : ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (L : (t'.schemeAt j).IdealSheafData)
    (h : L = (K i).comap (c.mapToEarlierScheme j hj i (le_of_lt hi))) :
    L = (K (i + 1)).comap (c.mapToEarlierScheme j hj (i + 1) hi) := by
  have hilt : i < t.length := lt_of_lt_of_le hi (c.index_le_length j hj)
  have : AlgebraicGeometry.IsNoetherian (t.schemeAt (i + 1)) := hN (i + 1) hilt
  have hcenter : ((t.center i).comap (t.transitionMapSucc i)).comap (c.mapToEarlierScheme j hj (i + 1) hi) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← c.mapToEarlierScheme_eq_comp_blowupMorphism j hj i hi]
    exact c.comap_center_mapToEarlierScheme_eq_top_of_unmatched j hj i hi hmiss
  rw [h, hrec i hilt,
    FunctorialResolution.EmbeddedResolution.strictTransform_comap_of_comap_center_eq_top (t.transitionMapSucc i) (t.center i) (K i)
      (c.mapToEarlierScheme j hj (i + 1) hi) hcenter,
    ← Scheme.IdealSheafData.comap_comp, ← c.mapToEarlierScheme_eq_comp_blowupMorphism j hj i hi]
private theorem eq_comap_mapToEarlierScheme_of_le_of_index_ne {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : SequenceOfBlowups X'}
    {t : SequenceOfBlowups X} (c : SequenceOfBlowupsPullback φ t' t)
    (K : ∀ i : ℕ, (t.schemeAt i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.schemeAt i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = Blowup.strictTransform (t.transitionMapSucc i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (L : (t'.schemeAt j).IdealSheafData) (i₀ : ℕ) (hi₀ : i₀ ≤ c.idx j)
    (hmiss : ∀ i : ℕ, i₀ ≤ i → i < c.idx j → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (h : L = (K i₀).comap (c.mapToEarlierScheme j hj i₀ hi₀)) :
    ∀ i : ℕ, i₀ ≤ i → ∀ hi : i ≤ c.idx j, L = (K i).comap (c.mapToEarlierScheme j hj i hi) := by
  intro i hii
  induction i, hii using Nat.le_induction with
  | base => intro _; exact h
  | succ p hp ih =>
    intro hi
    have hplt : p < c.idx j := hi
    exact eq_comap_mapToEarlierScheme_succ_of_index_ne c K hN hrec j hj p hplt (hmiss p hp hplt) L (ih (le_of_lt hplt))
private theorem iteratedStrictTransform_succ_eq_comap_map {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : SequenceOfBlowups X'}
    {t : SequenceOfBlowups X} (c : SequenceOfBlowupsPullback φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.schemeAt i).IdealSheafData) (K' : ∀ j : ℕ, (t'.schemeAt j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.schemeAt i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.schemeAt j))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = Blowup.strictTransform (t.transitionMapSucc i) (t.center i) (K i))
    (hrec' : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = Blowup.strictTransform (t'.transitionMapSucc j) (t'.center j) (K' j))
    (j : ℕ) (hj : j < t'.length)
    (h : K' j = (K (c.idx j)).comap (c.map j (le_of_lt hj))) :
    K' (j + 1) = (K (c.idx (j + 1))).comap (c.map (j + 1) hj) := by
  have hidxlt : c.idx j < t.length := c.idx_lt j hj
  have : AlgebraicGeometry.IsNoetherian (t.schemeAt (c.idx j + 1)) := hN (c.idx j + 1) hidxlt
  have : AlgebraicGeometry.IsNoetherian (t'.schemeAt (j + 1)) := hN' (j + 1) hj
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.flat_map j (le_of_lt hj)
  have hsq := c.isPullback_blowupMorphism j hj
  have key := FunctorialResolution.EmbeddedResolution.comap_strictTransform_of_flat_of_isLocallyNoetherian
    (t.transitionMapSucc (c.idx j)) (c.map j (le_of_lt hj)) (t'.transitionMapSucc j)
    (c.mapToEarlierScheme (j + 1) hj (c.idx j + 1) (c.idx_strictMono j hj)) hsq
    (t.center (c.idx j)) (K (c.idx j)) (t.isBlowupAlongIdealSheaf_blowupMorphism (c.idx j) hidxlt)
  have e1 : K (c.idx j + 1)
      = Blowup.strictTransform (t.transitionMapSucc (c.idx j)) (t.center (c.idx j)) (K (c.idx j)) :=
    hrec (c.idx j) hidxlt
  have e2 : K' (j + 1)
      = (K (c.idx j + 1)).comap (c.mapToEarlierScheme (j + 1) hj (c.idx j + 1) (c.idx_strictMono j hj)) := by
    rw [hrec' j hj, e1, key, h, c.center_comap j hj]
  have hmiss : ∀ i : ℕ, c.idx j + 1 ≤ i → i < c.idx (j + 1) →
      ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
    fun i h1 h2 => c.index_ne_of_index_lt_of_lt_index_succ j hj i h1 h2
  have hfin := eq_comap_mapToEarlierScheme_of_le_of_index_ne c K hN hrec (j + 1) hj (K' (j + 1)) (c.idx j + 1)
    (c.idx_strictMono j hj) hmiss e2 (c.idx (j + 1)) (c.idx_strictMono j hj) le_rfl
  rw [c.mapToEarlierScheme_index (j + 1) hj] at hfin
  exact hfin
private theorem iteratedStrictTransform_eq_comap_lastMap_of_sequence {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : SequenceOfBlowups X'}
    {t : SequenceOfBlowups X} (c : SequenceOfBlowupsPullback φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.schemeAt i).IdealSheafData) (K' : ∀ j : ℕ, (t'.schemeAt j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.schemeAt i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.schemeAt j))
    (hzero : K' 0 = (K 0).comap (c.mapToEarlierScheme 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = Blowup.strictTransform (t.transitionMapSucc i) (t.center i) (K i))
    (hrec' : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = Blowup.strictTransform (t'.transitionMapSucc j) (t'.center j) (K' j)) :
    K' t'.length = (K t.length).comap c.lastMap := by
  have main : ∀ (j : ℕ) (hj : j ≤ t'.length), K' j = (K (c.idx j)).comap (c.map j hj) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hmiss : ∀ i : ℕ, 0 ≤ i → i < c.idx 0 → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
        fun i _ h2 => c.index_ne_of_lt_index_zero i h2
      have hfin := eq_comap_mapToEarlierScheme_of_le_of_index_ne c K hN hrec 0 hj (K' 0) 0 (Nat.zero_le _) hmiss hzero
        (c.idx 0) (Nat.zero_le _) le_rfl
      rw [c.mapToEarlierScheme_index 0 hj] at hfin
      exact hfin
    | succ m ih =>
      intro hj
      exact iteratedStrictTransform_succ_eq_comap_map c K K' hN hN' hrec hrec' m hj (ih (Nat.le_of_lt hj))
  have hend := main t'.length le_rfl
  have hLastMap : c.lastMap = c.map t'.length le_rfl ≫ eqToHom (congrArg t.schemeAt c.idx_length) := rfl
  rw [hend, hLastMap, Scheme.IdealSheafData.comap_comp, comap_eqToHom_of_eq]
  exact c.idx_length
namespace SequenceOfBlowupsPullback
section
variable {X X' : Scheme.{u}} {φ : X' ⟶ X}
end
section
variable {k k' : Type u} [Field k] [Field k']
variable {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
variable {g : Y ⟶ X}
variable {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
variable {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
end
end SequenceOfBlowupsPullback
end FunctorialResolution.EmbeddedResolution
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.SequenceOfBlowupsPullback
variable {k k' : Type u} [Field k] [Field k']
variable {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
variable {g : Y ⟶ X}
variable {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
variable {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
namespace FunctorialResolution.EmbeddedResolution.SequenceOfBlowupsPullback
theorem _root_.solution {s : MarkedBlowupSequenceData p I m E} {s' : MarkedBlowupSequenceData q I' m E'}
    (d : SequenceOfBlowupsPullback g s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
    [AlgebraicGeometry.Flat g]
    (K : ∀ i : ℕ, (s.obj i).IdealSheafData) (K' : ∀ j : ℕ, (s'.obj j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (hzero : K' 0 = (K 0).comap (d.mapToEarlierScheme 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      K (i + 1) = Blowup.strictTransform (s.map i) (s.center i) (K i))
    (hrec' : ∀ j : ℕ, j < s'.length →
      K' (j + 1) = Blowup.strictTransform (s'.map j) (s'.center j) (K' j)) :
    K' s'.length = (K s.length).comap d.lastMap := by
  refine iteratedStrictTransform_eq_comap_lastMap_of_sequence d K K' ?_ ?_ hzero ?_ ?_
  · intro i hi
    exact hN i hi
  · intro j hj
    exact hN' j hj
  · intro i hi
    rw [MarkedBlowupSequenceData.toMarkedSequence_blowupMorphism, MarkedBlowupSequenceData.toMarkedSequence_center]
    exact hrec i hi
  · intro j hj
    rw [MarkedBlowupSequenceData.toMarkedSequence_blowupMorphism, MarkedBlowupSequenceData.toMarkedSequence_center]
    exact hrec' j hj
end FunctorialResolution.EmbeddedResolution.SequenceOfBlowupsPullback

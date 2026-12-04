-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.eq_of_restrictIdeal_eq_of_iSup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:18:26.232034+00:00
-- url     : https://prove2.me/submissions/5f85271c-94ae-4250-af55-f97f142f2cee

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_1a.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupClosedSubscheme
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_ad.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformChart
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_6a.hex_81.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateSubscheme
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_28.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformSubscheme
import Theorems.hex_40.hex_1f.Thm_FunctorialResolution_EmbeddedResolution_ideal_eq_of_restrictIdeal_eq
import Theorems.hex_3f.hex_a1.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_of_le_of_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem mem_colonSpanSingleton {R : Type*} [CommRing R] (J : Ideal R) (x r : R) :
    r ∈ colonSpanSingleton J x ↔ r * x ∈ J := Iff.rfl
private theorem exists_pow_mul_mem_of_algebraMap_mem_map_of_isLocalizationAway {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : R) [IsLocalization.Away f S] (J : Ideal R) (x : R)
    (hx : algebraMap R S x ∈ Ideal.map (algebraMap R S) J) : ∃ n : ℕ, f ^ n * x ∈ J := by
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) S] at hx
  obtain ⟨⟨a, m⟩, hxa⟩ := hx
  rw [← map_mul] at hxa
  obtain ⟨c, hcx⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) S).mp hxa
  obtain ⟨q, hq⟩ := m.2
  obtain ⟨p, hp⟩ := c.2
  refine ⟨p + q, ?_⟩
  have key : f ^ (p + q) * x = (c : R) * (x * (m : R)) := by
    rw [← hp, ← hq]; ring
  rw [key, hcx]
  exact J.mul_mem_left _ a.2
private theorem ideal_le_of_restrictIdeal_eq_of_iSup_eq_top {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, restrictIdeal A (U i) = restrictIdeal B (U i))
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := by
  intro x hx
  have hV : IsAffineOpen (V : Y.Opens) := V.2
  obtain ⟨T, hT⟩ :
      ∃ T : Ideal ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens))),
        ∀ r, r ∈ T ↔ r * x ∈ B.ideal V :=
    ⟨colonSpanSingleton (B.ideal V) x, mem_colonSpanSingleton (B.ideal V) x⟩
  have hcover : (V : Y.Opens) ≤
      ⨆ g : (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))),
        Y.basicOpen (g : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) := by
    intro y hy
    have hy' : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    obtain ⟨i, hyi⟩ := Opens.mem_iSup.mp hy'
    obtain ⟨f, hfle, hyf⟩ := hV.exists_basicOpen_le (⟨y, hyi⟩ : ↥(U i)) hy
    have hAB : A.ideal (Y.affineBasicOpen f) = B.ideal (Y.affineBasicOpen f) :=
      ideal_eq_of_restrictIdeal_eq A B (Y.affineBasicOpen f)
        (restrictIdeal_eq_of_le_of_eq hfle (h i))
    have := hV.isLocalization_basicOpen f
    have halg : algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f))) =
        (Y.presheaf.map (CategoryTheory.homOfLE (Y.basicOpen_le f)).op).hom := rfl
    have hmem : algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f))) x ∈
        Ideal.map (algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f)))) (B.ideal V) := by
      rw [halg, B.map_ideal_basicOpen V f, ← hAB, ← A.map_ideal_basicOpen V f]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_algebraMap_mem_map_of_isLocalizationAway f (B.ideal V) x hmem
    have hgT : f ^ (n + 1) ∈ T := by
      have hmul : f ^ (n + 1) * x ∈ B.ideal V := by
        have hfx : f ^ (n + 1) * x = f * (f ^ n * x) := by ring
        rw [hfx]
        exact Ideal.mul_mem_left _ _ hn
      exact (hT _).mpr hmul
    have hyg : y ∈ Y.basicOpen (f ^ (n + 1)) := by
      rw [AlgebraicGeometry.Scheme.basicOpen_pow]
      · exact hyf
      · exact Nat.succ_pos n
    exact Opens.mem_iSup.mpr ⟨⟨f ^ (n + 1), hgT⟩, hyg⟩
  have hspan : Ideal.span (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) = ⊤ :=
    hV.self_le_iSup_basicOpen_iff.mp hcover
  have hTtop : T = ⊤ := by
    rw [← Ideal.span_eq T, hspan]
  have h1 : (1 : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) ∈ T := by
    rw [hTtop]; exact Submodule.mem_top
  have h2 := (hT 1).mp h1
  rwa [one_mul] at h2
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, restrictIdeal A (U i) = restrictIdeal B (U i)) : A = B :=
  AlgebraicGeometry.Scheme.IdealSheafData.ext
    (funext fun V =>
      le_antisymm (ideal_le_of_restrictIdeal_eq_of_iSup_eq_top A B U hU h V)
        (ideal_le_of_restrictIdeal_eq_of_iSup_eq_top B A U hU (fun i => (h i).symm) V))
end FunctorialResolution.EmbeddedResolution

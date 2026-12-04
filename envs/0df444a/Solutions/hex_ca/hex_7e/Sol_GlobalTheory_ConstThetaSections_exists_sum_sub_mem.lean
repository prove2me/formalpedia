-- Prove2me | solution 1 for GlobalTheory.ConstThetaSections.exists_sum_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:49:43.156334+00:00
-- url     : https://prove2.me/submissions/15e5ab62-02c4-4302-936e-da3358afd008

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ConstThetaSections
namespace GlobalTheory.ConstThetaSections
theorem _root_.solution {S T : Type} {i : S → T} (hi : Function.Injective i) {n : S → ℕ} {c : S → ℂ}
    {h : T → ℂ⟦X⟧} (h₁ : ∀ mu, h (i mu) = PowerSeries.X ^ n mu * PowerSeries.C (c mu)) (h₂ : ∀ x, (∀ mu, i mu ≠ x) → h x = 0)
    {L : ℕ → Finset S} (hL : ∀ k mu, mu ∈ L k ↔ n mu = k) (e : ℕ) (F : Finset T) :
    ∃ F', F ⊆ F' ∧ (PowerSeries.X : ℂ⟦X⟧) ^ e ∣ ∑ x ∈ F', h x - PowerSeries.mk fun k => ∑ mu ∈ L k, c mu := by
  classical
  refine ⟨F ∪ ((Finset.range e).biUnion L).image i, Finset.subset_union_left,
    PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_⟩
  rw [map_sub, map_sum, PowerSeries.coeff_mk, sub_eq_zero, ← Finset.sum_subset (s₁ := (L k).image i),
    Finset.sum_image hi.injOn]
  · refine Finset.sum_congr rfl fun mu hmu => ?_
    rw [h₁, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, if_pos ((hL _ _).1 hmu).symm, _root_.one_mul]
  · exact (Finset.image_subset_image (Finset.subset_biUnion_of_mem L (Finset.mem_range.2 hk))).trans
      Finset.subset_union_right
  · intro x _ hx
    by_cases hx' : ∃ mu, i mu = x
    · obtain ⟨mu, rfl⟩ := hx'
      rw [h₁, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, if_neg, zero_mul]
      exact fun hk' => hx (Finset.mem_image_of_mem _ ((hL _ _).2 hk'.symm))
    · rw [h₂ x fun mu e => hx' ⟨mu, e⟩, map_zero]
end GlobalTheory.ConstThetaSections

-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_res_algClosed_76a7e1e51684
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:14:36.803076+00:00
-- url     : https://prove2.me/submissions/dbd0cf70-2f50-4c29-951e-f7e3b9fa7d19

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
import Theorems.hex_a3.hex_24.Thm_P2M_Formalism_BasicNotions_Examples__Ur_norm_le_of_integral_69c3103ed369
import Theorems.hex_3d.hex_61.Thm_P2M_Formalism_BasicNotions_Examples__Ur_lifts_of_coeff_f3d752f1dd10
import Theorems.hex_44.hex_6d.Thm_P2M_Formalism_BasicNotions_Examples__Ur_norm_aeval_lt_3f3cad332a2c
import Theorems.hex_0b.hex_c7.Thm_P2M_Formalism_BasicNotions_Examples__Ur_norm_aeval_le_fc99b57a0a99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution [IsAlgClosed C] (hM : Maximal (fun M => Disc M π) M) :
    IsAlgClosed (ResidueField (ball M)) := by
  refine IsAlgClosed.of_exists_root _ fun fb hm hirr => ?_
  obtain ⟨f, hf, hdeg, hfm⟩ := lifts_and_degree_eq_and_monic
    (show fb ∈ lifts (residue (ball M)) from map_surjective _ residue_surjective fb) hm
  have hd0 : f.degree ≠ 0 := by rw [hdeg]; exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective C Subtype.val_injective f hd0
  have hint : IsIntegral (ball M) α := ⟨f, hfm, hα⟩
  have hα1 := norm_le_of_integral M hint
  have unit : ∀ g : (ball M)[X], g.degree < f.degree → g.map (residue _) ≠ 0 → ‖aeval α g‖ = 1 := by
    intro g hg hg0
    have hc : IsCoprime fb (g.map (residue _)) := hirr.coprime_iff_not_dvd.mpr fun hdv =>
      absurd ((degree_le_of_dvd hdv hg0).trans degree_map_le) (not_le.mpr (hdeg ▸ hg))
    obtain ⟨a, b, hab⟩ := hc
    obtain ⟨a, rfl⟩ := map_surjective _ residue_surjective a
    obtain ⟨b, rfl⟩ := map_surjective _ residue_surjective b
    have h2 := norm_aeval_lt M (a * f + b * g - 1)
      (by rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hf, hab]; simp) hα1
    rw [map_sub, map_add, map_mul, map_mul, hα, mul_zero, zero_add, map_one] at h2
    have h3 : ‖aeval α b * aeval α g‖ = 1 := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (x := aeval α b * aeval α g - 1) (y := 1) (by rw [norm_one]; exact h2.ne)
      rwa [sub_add_cancel, norm_one, max_eq_right h2.le] at this
    rw [norm_mul] at h3
    refine le_antisymm (norm_aeval_le M g hα1) ?_
    nlinarith [norm_aeval_le M b hα1, norm_nonneg (aeval α g), norm_nonneg (aeval α b)]
  have hintM : IsIntegral M α := hint.tower_top
  have hDisc : Disc (IntermediateField.adjoin M {α}).toSubfield π := fun x hx hx0 => by
    have hx' : x ∈ Algebra.adjoin M {α} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hintM.isAlgebraic]; exact hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
    obtain ⟨q, rfl⟩ := hx'
    let F := f.map (algebraMap (ball M) M)
    have hF : F.Monic := hfm.map _
    let g := q %ₘ F
    have hgx : aeval α g = aeval α q := aeval_modByMonic_eq_self_of_root (by rw [aeval_map_algebraMap, hα])
    have hg0 : g ≠ 0 := fun h => hx0 (by
      show aeval α q = 0
      rw [← hgx, h, map_zero])
    obtain ⟨i, hi, hmax⟩ := g.support.exists_max_image (fun n => ‖(g.coeff n : C)‖) (support_nonempty.mpr hg0)
    have hc0 : g.coeff i ≠ 0 := mem_support_iff.mp hi
    have hc0' : (g.coeff i : C) ≠ 0 := fun h => hc0 (Subtype.ext h)
    obtain ⟨g0, hg0e, hg0d⟩ := (mem_lifts_and_degree_eq (lifts_of_coeff M (Polynomial.C (g.coeff i)⁻¹ * g) fun n => by
      rw [coeff_C_mul]
      push_cast
      rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.mpr hc0')]
      by_cases hn : n ∈ g.support
      · exact hmax n hn
      · rw [notMem_support_iff.mp hn]; simp))
    have hco : g0.coeff i = 1 := IsFractionRing.injective (ball M) M (by
      rw [← coeff_map, hg0e, coeff_C_mul, inv_mul_cancel₀ hc0, map_one])
    have hu := unit g0 (by
      rw [hg0d, degree_C_mul (inv_ne_zero hc0), ← hfm.degree_map (algebraMap (ball M) M)]
      exact degree_modByMonic_lt q hF) (fun h => by
      have := congrArg (coeff · i) h
      simp [hco] at this)
    rw [← aeval_map_algebraMap M, hg0e, map_mul, aeval_C, norm_mul, hgx] at hu
    obtain ⟨n, hn⟩ := hM.1 _ (g.coeff i).2 hc0'
    refine ⟨n, ?_⟩
    have e : ‖algebraMap M C (g.coeff i)⁻¹‖ = ‖(g.coeff i : C)‖⁻¹ := by rw [map_inv₀, norm_inv]; rfl
    rw [e, inv_mul_eq_one₀ (norm_ne_zero_iff.mpr hc0')] at hu
    exact hu.symm.trans hn
  have hαM : α ∈ M := hM.2 hDisc (fun y hy => (IntermediateField.adjoin M {α}).algebraMap_mem ⟨y, hy⟩)
    (IntermediateField.mem_adjoin_simple_self M α)
  refine ⟨residue _ ⟨α, hαM, hα1⟩, ?_⟩
  have : f.eval ⟨α, hαM, hα1⟩ = 0 := Subtype.val_injective (by
    exact (aeval_algebraMap_apply C (⟨α, hαM, hα1⟩ : ball M) f).symm.trans hα)
  rw [← hf, eval_map, eval₂_at_apply, this, map_zero]
end Formalism.BasicNotions.Examples₂.Ur

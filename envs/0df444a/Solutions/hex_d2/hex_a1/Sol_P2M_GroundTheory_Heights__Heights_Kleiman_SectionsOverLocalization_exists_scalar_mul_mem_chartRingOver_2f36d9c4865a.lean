-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_scalar_mul_mem_chartRingOver_2f36d9c4865a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:11.749137+00:00
-- url     : https://prove2.me/submissions/d1504301-e2db-460c-8ab0-406fccf45b09

import Mathlib
import Definitions.hex_b5.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreRest
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_3b.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsScalarMulMemChartRingOver
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
variable {S : Type} [CommRing S] {F : Type} [Field F] [Algebra S F] {Ω : Type} [Field Ω] [Algebra S Ω]
  [Algebra F Ω] [IsScalarTower S F Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution [IsDomain S] [IsFractionRing S F] {N : ℕ} (x : Fin (N + 1) → Ω)
    (c : Unit → Fin (N + 1)) {b : Ω} (hb : b ∈ chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) c) :
    ∃ s : S, algebraMap S Ω s ≠ 0 ∧ algebraMap S Ω s * b ∈ chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) c := by
  induction hb using Algebra.adjoin_induction with
  | mem u hu => exact ⟨1, by simp, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hu⟩
  | algebraMap f =>
    obtain ⟨a, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := S) f
    have ht' : algebraMap S F t ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ht
    have hte : algebraMap S Ω t = algebraMap F Ω (algebraMap S F t) := IsScalarTower.algebraMap_apply S F Ω t
    have htΩ : algebraMap S Ω t ≠ 0 := by
      rw [hte]
      exact (map_ne_zero (algebraMap F Ω)).mpr ht'
    refine ⟨t, htΩ, ?_⟩
    have e : algebraMap S Ω t * algebraMap F Ω (algebraMap S F a / algebraMap S F t) = algebraMap S Ω a := by
      rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        mul_div_cancel₀ _ htΩ]
    rw [e]
    exact Subalgebra.algebraMap_mem _ a
  | add u v _ _ hu hv =>
    obtain ⟨s, hs, hsu⟩ := hu
    obtain ⟨t, ht, htv⟩ := hv
    refine ⟨s * t, by rw [map_mul]; exact mul_ne_zero hs ht, ?_⟩
    have e : algebraMap S Ω (s * t) * (u + v) =
        algebraMap S Ω t * (algebraMap S Ω s * u) + algebraMap S Ω s * (algebraMap S Ω t * v) := by
      rw [map_mul]; ring
    rw [e]
    exact add_mem (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ t) hsu)
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ s) htv)
  | mul u v _ _ hu hv =>
    obtain ⟨s, hs, hsu⟩ := hu
    obtain ⟨t, ht, htv⟩ := hv
    refine ⟨s * t, by rw [map_mul]; exact mul_ne_zero hs ht, ?_⟩
    have e : algebraMap S Ω (s * t) * (u * v) = (algebraMap S Ω s * u) * (algebraMap S Ω t * v) := by
      rw [map_mul]; ring
    rw [e]
    exact Subalgebra.mul_mem _ hsu htv
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization

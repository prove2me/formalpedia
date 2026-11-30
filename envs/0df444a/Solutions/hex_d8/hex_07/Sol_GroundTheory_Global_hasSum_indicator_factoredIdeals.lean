-- Prove2me | solution 1 for GroundTheory.Global.hasSum_indicator_factoredIdeals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T08:41:11.603283+00:00
-- url     : https://prove2.me/submissions/fc32a09a-6f43-4662-b31a-002f6bf769e0

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f2.hex_bf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SummableAbsNormRpowInv
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Theorems.hex_9c.hex_f8.Thm_GroundTheory_Global_factoredIdeals_empty
import Theorems.hex_f9.hex_10.Thm_GroundTheory_Global_pow_mul_mem_factoredIdeals_insert
import Theorems.hex_26.hex_ef.Thm_GroundTheory_Global_pow_mul_inj
import Theorems.hex_3e.hex_8b.Thm_GroundTheory_Global_exists_pow_mul_of_mem_factoredIdeals_insert
import Theorems.hex_25.hex_a6.Thm_GroundTheory_Global_norm_lt_one_of_summable
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply



set_option autoImplicit false
open Topology Filter NumberField IsDedekindDomain WithZero FractionalIdeal Function Ideal
open scoped NumberField.AdeleRing nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (g : Ideal R →* ℂ)
namespace GroundTheory.Global
theorem _root_.solution (hsum : Summable fun I ↦ ‖g I‖)
    (S : Finset (HeightOneSpectrum R)) :
    HasSum ((factoredIdeals S).indicator g) (∏ v ∈ S, (1 - g v.asIdeal)⁻¹) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [factoredIdeals_empty, Finset.prod_empty]
    have h : ({⊤} : Set (Ideal R)).indicator g = fun I ↦ if I = ⊤ then 1 else 0 := by
      ext I
      by_cases h : I = ⊤
      · rw [h, Set.indicator_of_mem (Set.mem_singleton _), if_pos rfl, ← Ideal.one_eq_top,
          map_one]
      · rw [Set.indicator_of_notMem (by simpa using h), if_neg h]
    rw [h]
    exact hasSum_ite_eq ⊤ 1
  | insert v S hv ih =>
    rw [Finset.prod_insert hv]
    have hlt := norm_lt_one_of_summable g hsum v
    have hgeo := hasSum_geometric_of_norm_lt_one hlt
    have hgeo' : Summable fun k : ℕ ↦ ‖g v.asIdeal ^ k‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hlt
    have hind : Summable fun I ↦ ‖(factoredIdeals S).indicator g I‖ :=
      hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun I ↦ norm_indicator_le_norm_self g I
    have hprod := hgeo.mul ih (summable_mul_of_summable_norm hgeo' hind)
    set F : ℕ × Ideal R → ℂ := fun x ↦ g v.asIdeal ^ x.1 * (factoredIdeals S).indicator g x.2
      with hF
    have hmemF : ∀ x : ℕ × Ideal R, F x ≠ 0 → x.2 ∈ factoredIdeals S := by
      intro x hx
      by_contra h
      apply hx
      simp only [hF, Set.indicator_of_notMem h, mul_zero]
    have hndvd : ∀ {J : Ideal R}, J ∈ factoredIdeals S → ¬ v.asIdeal ∣ J := fun hJ h ↦ hv (hJ.2 v h)
    refine (hasSum_iff_hasSum_of_ne_zero_bij (fun x : support F ↦ v.asIdeal ^ (x : ℕ × Ideal R).1 *
      (x : ℕ × Ideal R).2) ?_ ?_ ?_).2 hprod
    · rintro ⟨⟨k, I⟩, hx⟩ ⟨⟨j, J⟩, hy⟩ h
      obtain ⟨rfl, rfl⟩ := pow_mul_inj (hndvd (hmemF _ hx)) (hndvd (hmemF _ hy)) h
      rfl
    · intro I hI
      rw [mem_support] at hI
      have hI' : I ∈ factoredIdeals (insert v S) := Set.mem_of_indicator_ne_zero hI
      obtain ⟨k, J, hJ, rfl⟩ := exists_pow_mul_of_mem_factoredIdeals_insert hI'
      refine ⟨⟨(k, J), ?_⟩, rfl⟩
      rw [mem_support]
      simp only [hF, Set.indicator_of_mem hJ]
      rwa [Set.indicator_of_mem hI', map_mul, map_pow] at hI
    · rintro ⟨⟨k, J⟩, hx⟩
      have hJ := hmemF _ hx
      simp only [hF]
      rw [Set.indicator_of_mem hJ, Set.indicator_of_mem (pow_mul_mem_factoredIdeals_insert hJ k),
        map_mul, map_pow]
end GroundTheory.Global

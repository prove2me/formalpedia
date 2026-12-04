-- Prove2me | solution 1 for GlobalTheory.TypeValues.val_sq_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:31:45.533028+00:00
-- url     : https://prove2.me/submissions/80ea2338-475f-450b-9526-26297d91e1fa

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Theorems.hex_3d.hex_ba.Thm_GlobalTheory_TypeValues_val_atFin
import Theorems.hex_0f.hex_91.Thm_GlobalTheory_TypeValues_intValuation_eq_of_mem
import Theorems.hex_67.hex_d4.Thm_GlobalTheory_TypeValues_exists_norm
import Theorems.hex_43.hex_81.Thm_Formalism_DivisionValues_ReductionFirst_cO_cO
import Theorems.hex_55.hex_c9.Thm_Formalism_DivisionValues_ValuationRepresentative_cO_cO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_c5.hex_06.Thm_GlobalTheory_Mem_Chr_HChar_val_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory GlobalTheory.TypeValues
open Formalism.L2.Col
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.TypeValues
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) {χ : HChar E} (ht : χ.TrivOn F) {v : HeightOneSpectrum (𝓞 E)}
    (hu : χ.UnrAt v) (hv : conjPrime₂ v = v) : χ.val v ^ 2 = 1 := by
  have hmem : ∀ a, cO E a ∈ v.asIdeal ↔ a ∈ v.asIdeal := fun a => by rw [← mem_conjP, hv]
  have hab : aboveF (L := E) F (v.under (𝓞 F)) = {v} := by
    ext P
    rw [aboveF, Set.Finite.mem_toFinset, Finset.mem_singleton]
    refine ⟨fun h => HeightOneSpectrum.ext (P.isMaximal.eq_of_le v.isPrime.ne_top fun a ha => ?_), fun h => by rw [h]; rfl⟩
    obtain ⟨f, hf⟩ := exists_norm hc a
    have h1 : f ∈ (P.under (𝓞 F)).asIdeal := by
      show algebraMap (𝓞 F) (𝓞 E) f ∈ P.asIdeal
      rw [hf]; exact P.asIdeal.mul_mem_right _ ha
    rw [show P.under (𝓞 F) = v.under (𝓞 F) from h] at h1
    have h2 : algebraMap (𝓞 F) (𝓞 E) f ∈ v.asIdeal := h1
    rw [hf] at h2
    exact (v.isPrime.mem_or_mem h2).elim id (hmem a).1
  obtain ⟨a, ha1, ha2⟩ : ∃ a ∈ v.asIdeal, a ∉ v.asIdeal ^ 2 := by
    have := Ideal.pow_succ_lt_pow v.ne_bot 1 (P := v.asIdeal)
    rw [pow_one] at this
    exact SetLike.exists_of_lt this
  have hb2 : cO E a ∉ v.asIdeal ^ 2 := fun h => ha2 (by
    have h1 := Ideal.mem_map_of_mem (cO E) h
    rw [cO_cO, Ideal.map_pow] at h1
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => (hmem x).2 hx) 2 h1)
  have hne : ∀ x : 𝓞 E, x ∉ v.asIdeal ^ 2 → (x : E) ≠ 0 := fun x hx h0 => by
    have h1 : x = 0 := by exact_mod_cast h0
    exact hx (h1 ▸ zero_mem _)
  have hval : ∀ (x : 𝓞 E) (_ : x ∈ v.asIdeal) (h2 : x ∉ v.asIdeal ^ 2), χ.locK v (Units.mk0 _ (hne x h2)) = χ.val v :=
    fun x h1 h2 => χ.val_eq hu _ (by
      unfold IsUnifAt
      rw [val_atFin v _ x rfl, intValuation_eq_of_mem h1 h2])
  obtain ⟨f, hf⟩ := exists_norm hc a
  have hfE : algebraMap F E (f : F) = (a : E) * (cO E a : 𝓞 E) := by
    have := congrArg (algebraMap (𝓞 E) E) hf
    rw [map_mul] at this
    exact this
  have hf0 : (f : F) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hfE
    exact mul_ne_zero (hne a ha2) (hne _ hb2) hfE.symm
  have h := ht.1 (v.under (𝓞 F)) (Units.mk0 _ hf0)
  rw [HChar.resFin, hab, Finset.prod_singleton, MonoidHom.comp_apply,
    show upF F (Units.mk0 _ hf0) = Units.mk0 _ (hne a ha2) * Units.mk0 _ (hne _ hb2) from Units.ext hfE,
    map_mul, hval a ha1 ha2, hval _ ((hmem a).2 ha1) hb2] at h
  rw [sq, h]
end GlobalTheory.TypeValues

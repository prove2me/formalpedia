-- Prove2me | solution 1 for UpperTheory.V.Stick.carryPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:24:48.994126+00:00
-- url     : https://prove2.me/submissions/8bf666aa-024f-4004-9621-439c228b0f7c

import Definitions.hex_c7.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_Jacobi
import Definitions.hex_38.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_Sqfree
import Definitions.hex_4b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_SplitInj
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_SplitProd
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_7d.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_CarryPrime
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5a.hex_52.Thm_UpperTheory_V_Kum_class_map_mk0
import Theorems.hex_a6.hex_dd.Thm_UpperTheory_V_Stick_idMap_inv
import Theorems.hex_69.hex_d1.Thm_UpperTheory_V_Stick_jacobi
import Theorems.hex_d7.hex_1d.Thm_UpperTheory_V_Stick_splitInj
import Theorems.hex_0f.hex_29.Thm_UpperTheory_V_Stick_splitProd
import Theorems.hex_9f.hex_ee.Thm_UpperTheory_V_Stick_sqfree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open scoped nonZeroDivisors
namespace UpperTheory.V.Stick
theorem _root_.solution :
    ∀ (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K] (p : ℕ) [Fact p.Prime] (π : 𝓞 K →+* ZMod p), p.Coprime M →
    ∀ v : HeightOneSpectrum (𝓞 K), RingHom.ker π = v.asIdeal → ∀ a b : ZMod M,
    ∏ t : (ZMod M)ˣ, clMap (sg M K t)⁻¹.toRingEquiv (primeCl v) ^ carry M (a * t) (b * t) = 1 := by
  intro M _ K _ _ _ p _ π hp v hv a b
  classical
  have hprod : ∀ s : Finset (ZMod M)ˣ, (∏ t ∈ s, conjI M K (RingHom.ker π) t).IsPrincipal →
      ∏ t ∈ s, clMap (sg M K t)⁻¹.toRingEquiv (primeCl v) = 1 := by
    intro s hs
    unfold primeCl
    simp only [class_map_mk0]
    rw [← map_prod, ClassGroup.mk0_eq_one_iff, Submonoid.coe_finset_prod]
    simp only [idMap_inv]
    rw [← hv]
    exact hs
  have hall : ∏ t, clMap (sg M K t)⁻¹.toRingEquiv (primeCl v) = 1 := by
    apply hprod
    rw [(splitProd M K p π hp).2]
    exact ⟨⟨_, rfl⟩⟩
  have hterm : ∀ t : (ZMod M)ˣ, clMap (sg M K t)⁻¹.toRingEquiv (primeCl v) ^ carry M (a * t) (b * t)
      = if M ≤ (a * t).val + (b * t).val then clMap (sg M K t)⁻¹.toRingEquiv (primeCl v) else 1 := by
    intro t
    unfold carry
    split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun t _ => hterm t), ← Finset.prod_filter]
  by_cases ha : a = 0
  · have h0 : ∀ t ∈ (Finset.univ : Finset (ZMod M)ˣ), ¬ (M ≤ (a * t).val + (b * t).val) := by
      intro t _
      rw [ha, zero_mul, ZMod.val_zero, zero_add, not_le]
      exact ZMod.val_lt _
    rw [Finset.filter_false_of_mem h0, Finset.prod_empty]
  by_cases hb : b = 0
  · have h0 : ∀ t ∈ (Finset.univ : Finset (ZMod M)ˣ), ¬ (M ≤ (a * t).val + (b * t).val) := by
      intro t _
      rw [hb, zero_mul, ZMod.val_zero, add_zero, not_le]
      exact ZMod.val_lt _
    rw [Finset.filter_false_of_mem h0, Finset.prod_empty]
  by_cases hab : a + b = 0
  · have hb' : b = -a := eq_neg_of_add_eq_zero_right hab
    have h1 : ∀ t ∈ (Finset.univ : Finset (ZMod M)ˣ), M ≤ (a * t).val + (b * t).val := by
      intro t _
      have hat : a * (t : ZMod M) ≠ 0 := by
        intro h
        apply ha
        simpa using congrArg (· * ((t⁻¹ : (ZMod M)ˣ) : ZMod M)) h
      have hlt := ZMod.val_lt (a * (t : ZMod M))
      rw [hb', neg_mul, ZMod.neg_val, if_neg hat]
      omega
    rw [Finset.filter_true_of_mem h1]
    exact hall
  obtain ⟨J, hJ, hJt⟩ := jacobi M K p π hp a b ha hb hab
  have hsp := sqfree (𝓞 K) (ZMod M)ˣ (conjI M K (RingHom.ker π)) (splitInj M K p π hp)
    (splitProd M K p π hp).1 J (Finset.univ.filter fun t => ¬ (M ≤ (a * t).val + (b * t).val)) ?_ ?_
  · have hnot : ∏ t ∈ Finset.univ.filter (fun t : (ZMod M)ˣ => ¬ (M ≤ (a * t).val + (b * t).val)),
        clMap (sg M K t)⁻¹.toRingEquiv (primeCl v) = 1 := by
      apply hprod
      rw [← hsp]
      exact ⟨⟨J, rfl⟩⟩
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun t : (ZMod M)ˣ => M ≤ (a * t).val + (b * t).val)
      (fun t => clMap (sg M K t)⁻¹.toRingEquiv (primeCl v))
    rw [hnot, mul_one, hall] at hsplit
    exact hsplit
  · rw [(splitProd M K p π hp).2, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
    exact hJ
  · intro t
    rw [Finset.mem_filter, hJt t]
    unfold carry
    split_ifs with h <;> simp [h]
end UpperTheory.V.Stick

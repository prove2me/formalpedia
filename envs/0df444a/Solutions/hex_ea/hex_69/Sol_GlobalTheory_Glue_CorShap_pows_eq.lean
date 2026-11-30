-- Prove2me | solution 1 for GlobalTheory.Glue.CorShap.pows_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:37:54.729675+00:00
-- url     : https://prove2.me/submissions/ed68f020-e780-461e-93ef-3aef45caddf5

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
import Theorems.hex_e8.hex_b6.Thm_GlobalTheory_Glue_IsNTr_card_filter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.CorShap
namespace GlobalTheory.Glue.CorShap
theorem _root_.solution (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (L m : ℕ) (hm : 1 ≤ m) (hmL : m ≤ L) (u : (ZMod (p ^ L))ˣ)
    (hu : (u : ZMod (p ^ L)) = 1 + (p : ZMod (p ^ L)) ^ m) :
    orderOf u = p ^ (L - m) ∧ (Finset.range (p ^ (L - m))).image (fun k => u ^ k) =
      Finset.univ.filter (fun x : (ZMod (p ^ L))ˣ => (x : ZMod (p ^ L)).val ≡ 1 [MOD p ^ m]) := by
  have hpp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hpp.two_le; omega
  have hord : orderOf u = p ^ (L - m) := by
    rw [← orderOf_units, hu]
    have h := ZMod.orderOf_one_add_mul_prime_pow hpp m (by omega) (by nlinarith) 1
      (by exact_mod_cast hpp.not_dvd_one) (L - m)
    rw [Nat.sub_add_cancel hmL, Int.cast_one, mul_one] at h
    exact h
  refine ⟨hord, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hd : p ^ m ∣ p ^ L := pow_dvd_pow p hmL
    have h1 : (((u ^ k : (ZMod (p ^ L))ˣ) : ZMod (p ^ L)).val : ZMod (p ^ m)) = ((1 : ℕ) : ZMod (p ^ m)) := by
      rw [← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := hd), Units.val_pow_eq_pow_val, map_pow, hu, map_add, map_one,
        map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, add_zero, one_pow, Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 h1
  · rw [Finset.card_image_of_injOn, Finset.card_range, IsNTr.card_filter p L m hm hmL]
    intro a ha b hb hab
    have := (pow_inj_mod (x := u)).1 hab
    rwa [hord, Nat.mod_eq_of_lt (Finset.mem_range.1 ha), Nat.mod_eq_of_lt (Finset.mem_range.1 hb)] at this
end GlobalTheory.Glue.CorShap

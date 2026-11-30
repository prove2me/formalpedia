-- Prove2me | solution 1 for GlobalTheory.Glue.CorShap.mem_of_inZl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:48:23.882878+00:00
-- url     : https://prove2.me/submissions/a66ef440-3d90-4cc9-b034-00f784b5dd9d

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
import Theorems.hex_3f.hex_49.Thm_GlobalTheory_Glue_CorShap_nat_mem
import Theorems.hex_00.hex_8f.Thm_GlobalTheory_Glue_CorShap_int_mem
import Theorems.hex_d5.hex_38.Thm_GlobalTheory_Glue_IsNTr_isPrimitiveRoot_zt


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
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (p : ℕ) [Fact p.Prime]
    (A : ValuationSubring Ω) (hp : ((p : ℕ) : Ω) ∈ A.nonunits) (L : ℕ) (F : Ω) (hF : InZl ε p L F) : F ∈ A := by
  have hpp : p.Prime := Fact.out
  haveI : CharZero Ω := algebraRat.charZero Ω
  have hζ := IsNTr.isPrimitiveRoot_zt ε p L
  have hN : 0 < p ^ L := pow_pos hpp.pos L
  have hz : zt ε p L ∈ A := by
    rcases A.mem_or_inv_mem (zt ε p L) with h | h
    · exact h
    · have e : zt ε p L = (zt ε p L)⁻¹ ^ (p ^ L - 1) := by
        rw [inv_pow]; apply eq_inv_of_mul_eq_one_left; rw [← pow_succ', Nat.sub_add_cancel hN, hζ.pow_eq_one]
      rw [e]; exact pow_mem h _
  obtain ⟨D, hD, hDF⟩ := hF
  have hcl : (D : Ω) * F ∈ A :=
    (Subring.closure_le (t := A.toSubring)).2 (Set.singleton_subset_iff.2 hz) hDF
  have hcop : IsCoprime (D : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hpp).2 hD).symm
  obtain ⟨u, v, huv⟩ := hcop
  have e : (u : Ω) * D + v * p = 1 := by exact_mod_cast congrArg (fun x : ℤ => (x : Ω)) huv
  have hv : A.valuation (D : Ω) = 1 := by
    refine le_antisymm ((A.valuation_le_one_iff _).2 (nat_mem D)) ?_
    by_contra hlt
    push_neg at hlt
    have hp1 : A.valuation (p : Ω) < 1 := A.mem_nonunits_iff.1 hp
    have hu1 : A.valuation (u : Ω) ≤ 1 := (A.valuation_le_one_iff _).2 (int_mem u)
    have hv1 : A.valuation (v : Ω) ≤ 1 := (A.valuation_le_one_iff _).2 (int_mem v)
    have h1 : A.valuation ((u : Ω) * D + v * p) < 1 := by
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hu1) hlt
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hv1) hp1
    rw [e, map_one] at h1
    exact lt_irrefl _ h1
  have hD0 : (D : Ω) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
  have hDi : (D : Ω)⁻¹ ∈ A := (A.valuation_le_one_iff _).1 (by rw [map_inv₀, hv, inv_one])
  have := mul_mem hDi hcl
  rwa [inv_mul_cancel_left₀ hD0] at this
end GlobalTheory.Glue.CorShap

-- Prove2me | solution 1 for GlobalTheory.Glue.CorShap.fix_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:37:12.561326+00:00
-- url     : https://prove2.me/submissions/c0f3907a-755d-4c92-a53b-07d335a95f63

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
import Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
import Theorems.hex_d5.hex_38.Thm_GlobalTheory_Glue_IsNTr_isPrimitiveRoot_zt
import Theorems.hex_36.hex_98.Thm_GlobalTheory_Glue_IsNTr_zt_pow
import Theorems.hex_a9.hex_de.Thm_GlobalTheory_NTr_zt_pow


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
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
namespace GlobalTheory.Glue.CorShap
theorem _root_.solution (ε : Ω →+* ℂ) (p : ℕ) [Fact p.Prime] (L m : ℕ) (hmL : m ≤ L) (g : Ω ≃ₐ[ℚ] Ω) (t : ZMod (p ^ L))
    (hg : g (zt ε p L) = zt ε p L ^ t.val) : g (zt ε p m) = zt ε p m ↔ t.val ≡ 1 [MOD p ^ m] := by
  have hζm := IsNTr.isPrimitiveRoot_zt ε p m
  have hz : zt ε p L ^ p ^ (L - m) = zt ε p m := by
    have := IsNTr.zt_pow ε p m (L - m); rwa [Nat.add_sub_cancel' hmL] at this
  have e : g (zt ε p m) = zt ε p m ^ t.val := by
    rw [← hz, map_pow, hg, ← pow_mul, ← pow_mul, mul_comm]
  have hpos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have h1 : ∀ a, zt ε p m ^ a = zt ε p m ^ (a % p ^ m) := fun a => by
    conv_lhs => rw [← Nat.mod_add_div a (p ^ m), pow_add, pow_mul, hζm.pow_eq_one, one_pow, mul_one]
  rw [e]
  nth_rewrite 2 [← pow_one (zt ε p m)]
  rw [h1 t.val, h1 1]
  exact ⟨fun h => hζm.pow_inj (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) h, fun h => by rw [show t.val % p ^ m = 1 % p ^ m from h]⟩
end GlobalTheory.Glue.CorShap

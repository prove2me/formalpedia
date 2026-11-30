-- Prove2me | solution 1 for GlobalTheory.Shin.FreeHc.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:59:06.994245+00:00
-- url     : https://prove2.me/submissions/5c711fb9-3f6d-495f-beda-d3d6b7ed12b6

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_e9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharacterCosetSumEqZeroOfSubgroupSum
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_14.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumMemEq
import Definitions.hex_67.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneFixerSumVanishesHarishChandraInduction
import Theorems.hex_c5.hex_a1.Thm_GlobalTheory_Shin_FreeHc_hyp_eq
import Theorems.hex_69.hex_15.Thm_GlobalTheory_Shin_FreeHc_exists_row
import Theorems.hex_5e.hex_d0.Thm_GlobalTheory_Shin_FreeHc_finsum_mem_eq
import Theorems.hex_68.hex_af.Thm_GlobalTheory_Shin_FreeHc_sum_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.FreeHc
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.FreeHc
theorem _root_.solution {m : ℕ} [Fintype (GL (Fin m) F)] (Y : GL (Fin m) F → ℂ) (hY : ∀ x y, Y (y⁻¹ * x * y) = Y x)
    (hfree : HFree Y) (f : Fin m → F) (hf : f ≠ 0) : (∑ x, if x ∈ fixSet f then Y x else 0) = 0 := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd (_root_.funext fun (i : Fin 0) => Fin.elim0 i) hf
    · exact h
  obtain ⟨z, hz⟩ := exists_row hm f hf
  rw [← hz, ← sum_conj (eLast m hm) z Y]
  simp only [hY]
  rw [← finsum_mem_eq, ← hyp_eq hm]
  exact hfree hm
end GlobalTheory.Shin.FreeHc

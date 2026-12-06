-- Prove2me | solution 1 for PvsNP.shifted_native_equality_probe_width
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:28:26.347919+00:00
-- url     : https://prove2.me/submissions/0c6e06a8-b17b-41fa-94e9-4556c4fbc3ae

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

namespace PvsNP.NativeShiftedProbeRank

open scoped BigOperators

theorem split_clock (width stride offset phase high low : ℕ)
    (width_pos : 0 < width) (phase_bound : phase < stride) :
    let clock := stride * (width * high + low + offset) + phase
    (clock / (stride * width), clock % (stride * width)) =
      (high + (low + offset) / width, stride * ((low + offset) % width) + phase) := by
  dsimp only
  have base_pos : 0 < stride * width := Nat.mul_pos (by omega) width_pos
  have digit_lt : (low + offset) % width < width := Nat.mod_lt _ width_pos
  have rem_lt : stride * ((low + offset) % width) + phase < stride * width := by
    calc
      _ < stride * ((low + offset) % width) + stride :=
        Nat.add_lt_add_left phase_bound _
      _ = stride * ((low + offset) % width + 1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have expand : stride * (width * high + low + offset) + phase =
      stride * ((low + offset) % width) + phase +
        (stride * width) * (high + (low + offset) / width) := by
    conv_lhs =>
      rw [show width * high + low + offset = width * high + (low + offset) by omega]
      rw [← Nat.mod_add_div (low + offset) width]
    ring
  rw [expand, Nat.add_mul_div_left _ _ base_pos, Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt rem_lt, zero_add, Nat.mod_eq_of_lt rem_lt]

theorem carry_two_values (width low offset : ℕ) (width_pos : 0 < width)
    (low_bound : low < width) :
    (low + offset) / width = offset / width ∨
    (low + offset) / width = offset / width + 1 := by
  have lower : offset / width ≤ (low + offset) / width :=
    Nat.div_le_div_right (Nat.le_add_left _ _)
  have upper : (low + offset) / width < offset / width + 2 := by
    apply (Nat.div_lt_iff_lt_mul width_pos).2
    have residue := Nat.mod_lt offset width_pos
    have expanded := Nat.mod_add_div offset width
    rw [Nat.add_mul, Nat.mul_comm (offset / width)]
    omega
  omega

/-- An offset can split the equality probe between two carry classes. At
least half the columns remain in one class and still contain a diagonal
submatrix at the prescribed seam. -/
theorem width_lower_bound {F W : Type*} [Field F] [Fintype W]
    (width stride offset phase : ℕ) (width_pos : 0 < width) (phase_bound : phase < stride)
    (delta : F) (delta_ne : delta ≠ 0) (pre : ℕ → W → F) (post : W → ℕ → F)
    (agrees : ∀ high low : Fin width,
      let clock := stride * (width * high.val + low.val + offset) + phase
      (∑ z, pre (clock / (stride * width)) z * post z (clock % (stride * width))) =
        if high = low then delta else 0) :
    width ≤ 2 * Fintype.card W := by
  classical
  let first : Finset (Fin width) := Finset.univ.filter fun low =>
    (low.val + offset) / width = offset / width
  let rest : Finset (Fin width) := Finset.univ.filter fun low =>
    ¬ ((low.val + offset) / width = offset / width)
  have counts : first.card + rest.card = width := by
    calc
      _ = (Finset.univ : Finset (Fin width)).card :=
        Finset.card_filter_add_card_filter_not (s := Finset.univ) _
      _ = width := by simp
  obtain ⟨chosen, carry, half, sameCarry⟩ :
      ∃ (chosen : Finset (Fin width)) (carry : ℕ), width ≤ 2 * chosen.card ∧
        ∀ low ∈ chosen, (low.val + offset) / width = carry := by
    by_cases larger : rest.card ≤ first.card
    · refine ⟨first, offset / width, by omega, ?_⟩
      intro low hlo
      exact (Finset.mem_filter.mp hlo).2
    · refine ⟨rest, offset / width + 1, by omega, ?_⟩
      intro low hlo
      exact (carry_two_values width low.val offset width_pos low.isLt).resolve_left
        (Finset.mem_filter.mp hlo).2
  let Pre : Matrix (↥chosen) W F := fun high z => pre (high.val.val + carry) z
  let Post : Matrix W (↥chosen) F := fun z low =>
    post z (stride * ((low.val.val + offset) % width) + phase) * delta⁻¹
  have identity : Pre * Post = (1 : Matrix (↥chosen) (↥chosen) F) := by
    ext high low
    have split := split_clock width stride offset phase high.val.val low.val.val
      width_pos phase_bound
    dsimp only at split
    have quotient := congrArg Prod.fst split
    have rem := congrArg Prod.snd split
    dsimp only at quotient rem
    have hit := agrees high.val low.val
    dsimp only at hit
    rw [quotient, rem, sameCarry low.val low.property] at hit
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ z, pre (high.val.val + carry) z *
      (post z (stride * ((low.val.val + offset) % width) + phase) * delta⁻¹)) = _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hit]
    by_cases same : high = low
    · subst low
      simp [delta_ne]
    · have val_ne : high.val ≠ low.val := fun e => same (Subtype.ext e)
      simp [same, val_ne]
  have size : chosen.card ≤ Fintype.card W := by
    rw [← Fintype.card_coe chosen]
    calc
      _ = (Pre * Post).rank := by rw [identity, Matrix.rank_one]
      _ ≤ Pre.rank := Matrix.rank_mul_le_left _ _
      _ ≤ _ := Matrix.rank_le_card_width _
  omega

end PvsNP.NativeShiftedProbeRank

theorem solution {F W : Type} [Field F] [Fintype W]
    (width stride offset phase : ℕ) (width_pos : 0 < width) (phase_bound : phase < stride)
    (delta : F) (delta_ne : delta ≠ 0) (pre : ℕ → W → F) (post : W → ℕ → F)
    (agrees : ∀ high low : Fin width,
      let clock := stride * (width * high.val + low.val + offset) + phase
      (∑ z, pre (clock / (stride * width)) z * post z (clock % (stride * width))) =
        if high = low then delta else 0) :
    width ≤ 2 * Fintype.card W := by
  exact PvsNP.NativeShiftedProbeRank.width_lower_bound width stride offset phase width_pos phase_bound delta delta_ne pre post agrees

-- Prove2me | solution 1 for PI.SmithWork.exists_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:50:45.947131+00:00
-- url     : https://prove2.me/submissions/a9f3f635-11b0-4c04-97f5-1e3ab691504f

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
import Definitions.hex_0a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec
import Definitions.hex_d9.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_ExistsMoveRow
import Theorems.hex_a0.hex_68.Thm_PI_SmithWork_exists_row_gcd
import Theorems.hex_c4.hex_87.Thm_PI_SmithWork_exists_col_gcd
import Theorems.hex_b1.hex_e1.Thm_PI_SmithWork_exists_move_row
import Theorems.hex_39.hex_d3.Thm_PI_SmithWork_exists_move_col
import Theorems.hex_29.hex_5e.Thm_PI_SmithWork_Eqv_blk
import Theorems.hex_62.hex_76.Thm_PI_SmithWork_Eqv_mul_left
import Theorems.hex_aa.hex_10.Thm_PI_SmithWork_Eqv_mul_right
import Theorems.hex_58.hex_23.Thm_PI_SmithWork_Eqv_refl
import Theorems.hex_1e.hex_2f.Thm_PI_SmithWork_Eqv_trans
import Theorems.hex_6c.hex_8a.Thm_PI_SmithWork_addCol_apply
import Theorems.hex_1b.hex_08.Thm_PI_SmithWork_addRow_apply
import Theorems.hex_81.hex_a8.Thm_PI_SmithWork_blk_succ_succ
import Theorems.hex_2d.hex_c0.Thm_PI_SmithWork_blk_succ_zero
import Theorems.hex_6c.hex_6a.Thm_PI_SmithWork_blk_zero_succ
import Theorems.hex_8d.hex_8c.Thm_PI_SmithWork_blk_zero_zero
import Theorems.hex_40.hex_e5.Thm_PI_SmithWork_eq_blk
import Theorems.hex_9e.hex_1c.Thm_PI_SmithWork_isUnit_one_add_vecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.SmithWork.blk_succ_succ
attribute [local simp] PI.SmithWork.blk_succ_zero
attribute [local simp] PI.SmithWork.blk_zero_succ
attribute [local simp] PI.SmithWork.blk_zero_zero



set_option autoImplicit false
open PI PI.SmithWork
open Matrix
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
namespace PI.SmithWork
theorem _root_.solution {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ∃ (b : R) (D : Matrix (Fin n) (Fin n) R), Eqv A (blk b D) ∧ ∀ i k, b ∣ D i k := by
  by_cases hA : A = 0
  · refine ⟨0, 0, ?_, fun i k => by simp⟩
    have h0 : blk (0 : R) (0 : Matrix (Fin n) (Fin n) R) = A := by
      rw [hA]
      ext a c
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun k => ?_) c <;> simp
    rw [h0]
    exact Eqv.refl A
  let S : Set R := {r | r ≠ 0 ∧ ∃ B, Eqv A B ∧ B 0 0 = r}
  have hS : S.Nonempty := by
    obtain ⟨a, c, hac⟩ : ∃ a c, A a c ≠ 0 := by
      by_contra h
      push Not at h
      exact hA (by ext a c; simpa using h a c)
    obtain ⟨U, hU, h1⟩ := exists_move_row A 0 a
    obtain ⟨V, hV, h2⟩ := exists_move_col (U * A) 0 c
    exact ⟨A a c, hac, U * A * V, ((Eqv.refl A).mul_left hU).mul_right hV, by rw [h2, h1]⟩
  obtain ⟨b, ⟨hb0, B, hAB, hB⟩, hmin⟩ := (wellFounded_dvdNotUnit (α := R)).has_min S hS
  have key : ∀ g ∈ S, g ∣ b → b ∣ g := by
    rintro g hg ⟨x, hx⟩
    by_cases hxu : IsUnit x
    · obtain ⟨u, rfl⟩ := hxu
      exact ⟨↑u⁻¹, by rw [hx]; simp [mul_assoc]⟩
    · exact absurd ⟨hg.1, x, hxu, hx⟩ (hmin g hg)
  have hcol : ∀ B, Eqv A B → B 0 0 = b → ∀ j, b ∣ B j 0 := by
    intro B hAB hB j
    by_cases hj : j = 0
    · rw [hj, hB]
    obtain ⟨U, hU, h1, h2⟩ := exists_row_gcd B 0 j 0 (Ne.symm hj) (by rw [hB]; exact hb0)
    rw [hB] at h1
    have hmem : (U * B) 0 0 ∈ S :=
      ⟨fun h => hb0 (zero_dvd_iff.1 (h ▸ h1)), U * B, hAB.mul_left hU, rfl⟩
    exact (key _ hmem h1).trans h2
  have hrow : ∀ B, Eqv A B → B 0 0 = b → ∀ j, b ∣ B 0 j := by
    intro B hAB hB j
    by_cases hj : j = 0
    · rw [hj, hB]
    obtain ⟨V, hV, h1, h2⟩ := exists_col_gcd B 0 j 0 (Ne.symm hj) (by rw [hB]; exact hb0)
    rw [hB] at h1
    have hmem : (B * V) 0 0 ∈ S :=
      ⟨fun h => hb0 (zero_dvd_iff.1 (h ▸ h1)), B * V, hAB.mul_right hV, rfl⟩
    exact (key _ hmem h1).trans h2

  choose t ht using hcol B hAB hB
  let t' : Fin (n + 1) → R := fun j => if j = 0 then 0 else -t j
  have hL : IsUnit (1 + vecMulVec t' (Pi.single (0 : Fin (n + 1)) (1 : R))) :=
    isUnit_one_add_vecMulVec _ _ (by simp [t'])
  have hAB1 := hAB.mul_left hL
  have e1 := addRow_apply t' 0 B
  generalize (1 + vecMulVec t' (Pi.single (0 : Fin (n + 1)) (1 : R))) * B = B1 at hAB1 e1
  have h1_00 : B1 0 0 = b := by rw [e1]; simp [t', hB]
  have h1_c : ∀ i : Fin n, B1 i.succ 0 = 0 := by
    intro i
    rw [e1, ht, hB]
    simp [t', Fin.succ_ne_zero]
    ring

  choose s hs using hrow B1 hAB1 h1_00
  let s' : Fin (n + 1) → R := fun j => if j = 0 then 0 else -s j
  have hRt : IsUnit (1 + vecMulVec (Pi.single (0 : Fin (n + 1)) (1 : R)) s') :=
    isUnit_one_add_vecMulVec _ _ (by simp [s'])
  have hAB2 := hAB1.mul_right hRt
  have e2 := addCol_apply s' 0 B1
  generalize B1 * (1 + vecMulVec (Pi.single (0 : Fin (n + 1)) (1 : R)) s') = B2 at hAB2 e2
  have h2_00 : B2 0 0 = b := by rw [e2]; simp [s', h1_00]
  have h2_c : ∀ i : Fin n, B2 i.succ 0 = 0 := by
    intro i
    rw [e2, h1_c]
    simp
  have h2_r : ∀ k : Fin n, B2 0 k.succ = 0 := by
    intro k
    rw [e2, hs, h1_00]
    simp [s', Fin.succ_ne_zero]
  refine ⟨b, B2.submatrix Fin.succ Fin.succ, ?_, ?_⟩
  · have h := eq_blk B2 h2_r h2_c
    rw [h2_00] at h
    rw [← h]
    exact hAB2
  · intro i k
    have hU3 : IsUnit (1 + vecMulVec (Pi.single (0 : Fin (n + 1)) (1 : R)) (Pi.single i.succ 1)) :=
      isUnit_one_add_vecMulVec _ _ (by simp [Fin.succ_ne_zero])
    have e3 := addRow_apply (Pi.single (0 : Fin (n + 1)) (1 : R)) i.succ B2
    have h := hrow _ (hAB2.mul_left hU3) (by rw [e3]; simp [h2_00, h2_c]) k.succ
    rw [e3] at h
    simpa [h2_r] using h
end PI.SmithWork

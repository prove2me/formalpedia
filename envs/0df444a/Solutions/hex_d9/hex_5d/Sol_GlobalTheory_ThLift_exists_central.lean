-- Prove2me | solution 1 for GlobalTheory.ThLift.exists_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:36.457714+00:00
-- url     : https://prove2.me/submissions/98a97d5b-48c3-4571-8d06-0bf1bef5978a

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift
namespace GlobalTheory.ThLift
theorem _root_.solution : ∀ (N l n M : ℕ), l.Prime → ¬ l ∣ N → 1 ≤ n → 0 < M → N * l ^ n ∣ M →
    ∃ z : SL(2, ℤ), z ∈ CongruenceSubgroup.Gamma1 N ∧ z ∈ CongruenceSubgroup.Gamma0 l ∧
      -z ∈ CongruenceSubgroup.Gamma (l ^ n) ∧ ((en z 0 0 : ℤ) : ZMod (l ^ n)) = -1 ∧ ((en z 1 0 : ℤ) : ZMod (l ^ n)) = 0 ∧
      ∀ γ : SL(2, ℤ), z * γ * z⁻¹ * γ⁻¹ ∈ CongruenceSubgroup.Gamma M := by
  intro N l n M hl hlN hn hM hd
  obtain ⟨v, A, hA, hMe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' l hl.ne_one
  have cA : Nat.Coprime l A := (Nat.Prime.coprime_iff_not_dvd hl).2 hA
  have cN : Nat.Coprime l N := (Nat.Prime.coprime_iff_not_dvd hl).2 hlN
  have dN : N ∣ M := (dvd_mul_right _ _).trans hd
  have dL : l ^ n ∣ M := (dvd_mul_left _ _).trans hd
  have dl : l ∣ M := (dvd_pow_self l (by omega)).trans dL
  have dNA : N ∣ A := (cN.symm.pow_right v).dvd_of_dvd_mul_left (hMe ▸ dN)
  have dLv : l ^ n ∣ l ^ v := (cA.pow_left n).dvd_of_dvd_mul_right (hMe ▸ dL)
  obtain ⟨a, b, hab⟩ : IsCoprime ((l ^ v : ℕ) : ℤ) (A : ℤ) := Nat.isCoprime_iff_coprime.2 (cA.pow_left v)
  obtain ⟨x, hx⟩ : ∃ x : ℤ, x = 1 - 2 * b * A := ⟨_, rfl⟩
  have hx' : x = -1 + 2 * a * ((l ^ v : ℕ) : ℤ) := by rw [hx]; linear_combination (-2) * hab
  have hMz : (M : ℤ) = ((l ^ v : ℕ) : ℤ) * A := by exact_mod_cast hMe
  obtain ⟨t, ht⟩ : ∃ t : ℤ, x * x = 1 + t * M :=
    ⟨-4 * a * b, by rw [hMz]; linear_combination (x + 1) * hx + (-2 * b * A) * hx'⟩
  have zM : ∀ {D : ℕ}, D ∣ M → (M : ZMod D) = 0 := fun h => (ZMod.natCast_eq_zero_iff _ _).2 h
  have xN : (x : ZMod N) = 1 := by
    rw [hx]; simp [(ZMod.natCast_eq_zero_iff _ _).2 dNA]
  have xL : (x : ZMod (l ^ n)) = -1 := by
    rw [hx', Int.cast_add, Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).2 dLv]; simp
  let z : SL(2, ℤ) := ⟨!![x, -t ^ 2 * M; M, x * (1 - t * M)], by
    rw [Matrix.det_fin_two_of]; linear_combination (1 - t * M) * ht⟩
  have z00 : z 0 0 = x := rfl
  have z01 : z 0 1 = -t ^ 2 * M := rfl
  have z10 : z 1 0 = M := rfl
  have z11 : z 1 1 = x * (1 - t * M) := rfl
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, fun γ => ?_⟩
  · rw [CongruenceSubgroup.Gamma1_mem, z00, z11, z10]
    simp [xN, zM dN]
  · rw [CongruenceSubgroup.Gamma0_mem, z10]
    simp [zM dl]
  · rw [CongruenceSubgroup.Gamma_mem]
    simp [z00, z01, z10, z11, xL, zM dL]
  · exact xL
  · exact (Int.cast_natCast M).trans (zM dL)
  · rw [CongruenceSubgroup.Gamma_mem', map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, z00, z01, z10, z11, mul_comm]
end GlobalTheory.ThLift

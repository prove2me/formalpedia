-- Prove2me | solution 1 for GlobalTheory.TInv.exists_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:26:40.340879+00:00
-- url     : https://prove2.me/submissions/f2c89570-7b29-4630-a56e-5d64f5c3f224

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerRootOfInvariantTInvariant
import Theorems.hex_85.hex_df.Thm_GlobalTheory_TInv_cast_eq_of_dvd
import Theorems.hex_e7.hex_7e.Thm_GlobalTheory_TInv_exists_sl2_scalar_mod_coprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped MatrixGroups
namespace GlobalTheory.TInv
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
private lemma t_inv_mul_mul_t_mul_inv_mem_gamma {M : ℕ} (δ : SL(2, ℤ)) (hc : (M : ℤ) ∣ δ 1 0) (had : (M : ℤ) ∣ δ 0 0 - δ 1 1) :
    ModularGroup.T⁻¹ * δ * ModularGroup.T * δ⁻¹ ∈ CongruenceSubgroup.Gamma M := by
  have hc' : ((δ 1 0 : ℤ) : ZMod M) = 0 := by
    simpa using cast_eq_of_dvd (d := M) (c := 0) (by simpa using hc)
  have had' : ((δ 0 0 : ℤ) : ZMod M) = ((δ 1 1 : ℤ) : ZMod M) := cast_eq_of_dvd had
  rw [CongruenceSubgroup.Gamma_mem', map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
    mul_assoc, inv_mul_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T, hc', had'] <;> ring
end GlobalTheory.TInv
end
end

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.TInv
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
namespace GlobalTheory.TInv
theorem _root_.solution (N M l n : ℕ) (hl : l.Prime) (hlN : ¬ l ∣ N) (hN : 1 ≤ N) (hM : 0 < M) :
    ∃ δ : SL(2, ℤ), δ ∈ CongruenceSubgroup.Gamma1 N ∧ -δ ∈ CongruenceSubgroup.Gamma (l ^ n) ∧
      ModularGroup.T⁻¹ * δ * ModularGroup.T * δ⁻¹ ∈ CongruenceSubgroup.Gamma M := by
  obtain ⟨e, m, hlm, hM'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' l hl.one_lt.ne'
  have hcl : Nat.Coprime l m := (Nat.Prime.coprime_iff_not_dvd hl).mpr hlm
  have hcN : Nat.Coprime l N := (Nat.Prime.coprime_iff_not_dvd hl).mpr hlN
  have hcop : Nat.Coprime (N * m) (l ^ (n + e)) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.mul hcN.symm hcl.symm)
  obtain ⟨δ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_sl2_scalar_mod_coprime (N * m) (l ^ (n + e)) hcop
  have hN1 : (N : ℤ) ∣ ((N * m : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (Dvd.intro m rfl)
  have hln : ((l ^ n : ℕ) : ℤ) ∣ ((l ^ (n + e) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_pow l (Nat.le_add_right n e))
  have hln' : ((l ^ n : ℕ) : ℤ) ∣ ((N * m : ℕ) : ℤ) * ((l ^ (n + e) : ℕ) : ℤ) := Dvd.dvd.mul_left hln _
  have hMd : (M : ℤ) ∣ ((N * m : ℕ) : ℤ) * ((l ^ (n + e) : ℕ) : ℤ) := by
    have : M ∣ (N * m) * l ^ (n + e) := by
      rw [hM']
      exact ⟨N * l ^ n, by ring⟩
    exact_mod_cast this
  refine ⟨δ, ?_, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma1_mem]
    refine ⟨?_, ?_, ?_⟩
    · simpa using cast_eq_of_dvd (d := N) (dvd_trans hN1 h1)
    · simpa using cast_eq_of_dvd (d := N) (dvd_trans hN1 h2)
    · simpa using cast_eq_of_dvd (d := N) (c := 0) (by rw [sub_zero]; exact dvd_trans (hN1.mul_right _) h3)
  · rw [CongruenceSubgroup.Gamma_mem]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using cast_eq_of_dvd (d := l ^ n) (y := -δ 0 0) (c := 1) (by rw [← neg_add']; exact (dvd_trans hln h5).neg_right)
    · simpa using cast_eq_of_dvd (d := l ^ n) (y := -δ 0 1) (c := 0) (by rw [sub_zero]; exact (dvd_trans hln' h4).neg_right)
    · simpa using cast_eq_of_dvd (d := l ^ n) (y := -δ 1 0) (c := 0) (by rw [sub_zero]; exact (dvd_trans hln' h3).neg_right)
    · simpa using cast_eq_of_dvd (d := l ^ n) (y := -δ 1 1) (c := 1) (by rw [← neg_add']; exact (dvd_trans hln h6).neg_right)
  · exact t_inv_mul_mul_t_mul_inv_mem_gamma δ (dvd_trans hMd h3) (dvd_trans hMd h7)
end GlobalTheory.TInv

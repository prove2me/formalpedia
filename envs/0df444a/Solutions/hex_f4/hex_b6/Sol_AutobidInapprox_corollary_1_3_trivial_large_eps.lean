-- Prove2me | solution 1 for AutobidInapprox.corollary_1_3_trivial_large_eps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:36:20.198916+00:00
-- url     : https://prove2.me/submissions/e5b4b968-ab85-4d80-ac31-387cfe318a2e

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_20.hex_9e.Thm_AutobidInapprox_proposition_2_4_existence
import Theorems.hex_a8.hex_6e.Thm_AutobidInapprox_proposition_2_6
import Theorems.hex_58.hex_67.Thm_AutobidInapprox_opt_alloc_welfare_eq

noncomputable section
open Classical

namespace AutobidInapprox.C13T

variable {N S : Type} [Fintype N] [Fintype S]

theorem welfare_nonneg (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) {m : N → ℝ}
    {x : N → S → ℝ} (h : I.IsEquilibrium m x) : 0 ≤ I.welfare x := by
  unfold Instance.welfare
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (h.2.1 i j).1 (hv i j)

theorem welfare_le_opt [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) {m : N → ℝ}
    {x : N → S → ℝ} (h : I.IsEquilibrium m x) : I.welfare x ≤ I.optAllocWelfare := by
  rw [opt_alloc_welfare_eq I]
  unfold Instance.welfare
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  set c := Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j)
  have hc : ∀ i, I.val i j ≤ c := fun i => Finset.le_sup' (fun i => I.val i j) (Finset.mem_univ i)
  have hc0 : 0 ≤ c := le_trans (hv (Classical.arbitrary N) j) (hc _)
  calc ∑ i, x i j * I.val i j ≤ ∑ i, x i j * c :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (h.2.1 i j).1
    _ = (∑ i, x i j) * c := by rw [Finset.sum_mul]
    _ ≤ 1 * c := mul_le_mul_of_nonneg_right (h.2.2.2.1 j).1 hc0
    _ = c := one_mul c

end AutobidInapprox.C13T

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (ε : ℝ) (hε : 1 < ε) :
    (∃ m x, I.IsEquilibrium m x ∧
      (1 + ε) * sInf {v | ∃ m' x', I.IsEquilibrium m' x' ∧ v = I.welfare x'} ≤ I.welfare x) ↔
      I.optAllocWelfare = 0 := by
  have hv := hV.1
  have hbdd : BddBelow {v | ∃ m' x', I.IsEquilibrium m' x' ∧ v = I.welfare x'} := by
    refine ⟨0, ?_⟩
    rintro v ⟨m', x', h', rfl⟩
    exact C13T.welfare_nonneg I hv h'
  have hopt0 : 0 ≤ I.optAllocWelfare := by
    obtain ⟨m, x, h⟩ := proposition_2_4_existence I hV hNR
    exact le_trans (C13T.welfare_nonneg I hv h) (C13T.welfare_le_opt I hv h)
  constructor
  · rintro ⟨m, x, h, hle⟩
    have hinf : I.optAllocWelfare / 2 ≤
        sInf {v | ∃ m' x', I.IsEquilibrium m' x' ∧ v = I.welfare x'} := by
      refine le_csInf ⟨_, m, x, h, rfl⟩ ?_
      rintro v ⟨m', x', h', rfl⟩
      have := proposition_2_6 I hv hNR m' x' h'
      linarith
    have hW := C13T.welfare_le_opt I hv h
    have h1 : (1 + ε) * (I.optAllocWelfare / 2) ≤
        (1 + ε) * sInf {v | ∃ m' x', I.IsEquilibrium m' x' ∧ v = I.welfare x'} :=
      mul_le_mul_of_nonneg_left hinf (by linarith)
    nlinarith
  · intro h0
    obtain ⟨m, x, h⟩ := proposition_2_4_existence I hV hNR
    have hW0 : I.welfare x = 0 :=
      le_antisymm (h0 ▸ C13T.welfare_le_opt I hv h) (C13T.welfare_nonneg I hv h)
    refine ⟨m, x, h, ?_⟩
    have hinf := csInf_le hbdd ⟨m, x, h, rfl⟩
    rw [hW0] at hinf ⊢
    nlinarith

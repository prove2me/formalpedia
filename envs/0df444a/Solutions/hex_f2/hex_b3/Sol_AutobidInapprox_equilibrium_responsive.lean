-- Prove2me | solution 1 for AutobidInapprox.equilibrium_responsive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:22:50.594366+00:00
-- url     : https://prove2.me/submissions/e921c42a-4c99-4cac-9b18-06817eaeee6e

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hNR : I.NoReserve) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (T : ℕ) (hT : 1 ≤ T) (α β μ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsafe : ∀ i, I.msafe μ i ≤ m i) :
    I.IsResponsive T α β μ (fun _ => m) (fun _ => x) ∧
      I.seqWelfare T (fun _ => x) = I.welfare x := by
  obtain ⟨hseq, -, hwel⟩ := equilibrium_constant_seq I hNR m x heq T hT β hβ
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := fun i j => by
    unfold Instance.price; rw [heff]
    exact max_eq_right ((Finset.le_fold_max 0).2 (Or.inl le_rfl))
  refine ⟨⟨hseq, fun i t _ => hsafe i, 1, one_pos, fun s hs i t₁ ht₁ t₂ ht₂ hlen hr => ?_⟩, hwel⟩
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hlt : t₁ < t₂ := by
    have : (t₁ : ℝ) < t₂ := by nlinarith
    exact_mod_cast this
  by_cases hM : m i = I.M
  · -- the average of the constant multiplier `M` is `M`
    have hcard : ((Finset.Icc (t₁ + 1) t₂).card : ℝ) = (t₂ : ℝ) - t₁ := by
      rw [Nat.card_Icc, Nat.cast_sub (by omega)]; push_cast; ring
    have hpos : (0 : ℝ) < (t₂ : ℝ) - t₁ := by
      have : (t₁ : ℝ) < t₂ := by exact_mod_cast hlt
      linarith
    have : (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, (fun _ => m) τ i = I.M := by
      simp only
      rw [Finset.sum_const, nsmul_eq_mul, hcard, hM]; field_simp
    rw [this]; exact min_le_left _ _
  · -- binding RoS: the ratio is at most 1 < 1 + s
    exfalso
    have hbind := heq.2.2.2.2.2 i hM
    simp only [hprice] at hbind
    have ht₁mem : t₁ ∈ Finset.Icc t₁ (t₂ - 1) := by
      simp only [Finset.mem_Icc]; omega
    have h := hr t₁ ht₁mem
    have hval : I.cumValue (fun _ => x) i t₁ = I.cumPayment (fun _ => m) (fun _ => x) i t₁ := by
      unfold Instance.cumValue Instance.cumPayment
      simp only [hbind]
    have hle : I.ratio (fun _ => m) (fun _ => x) i t₁ ≤ 1 := by
      unfold Instance.ratio; rw [hval]; exact ENNReal.div_self_le_one
    have : ENNReal.ofReal (1 + s) ≤ 1 := h.trans hle
    rw [ENNReal.ofReal_le_one] at this
    linarith

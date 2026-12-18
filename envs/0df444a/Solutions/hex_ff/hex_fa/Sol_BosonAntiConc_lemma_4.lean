-- Prove2me | solution 1 for BosonAntiConc.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:48:36.745115+00:00
-- url     : https://prove2.me/submissions/a1827ee4-3565-4c33-a281-a015ea6075ff

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
open Matrix MeasureTheory Filter Topology Asymptotics

open BosonAntiConc

namespace Lemma4Aux

lemma Lop_of_succ (m k : ℕ) (X : Op m (k + 1)) :
    Lop m (DirectSum.of (fun n => Op m n) (k + 1) X) =
      DirectSum.of (fun n => Op m n) k (lowerMap m k X) := by
  unfold Lop
  rw [← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof]
  simp [DirectSum.lof_eq_of]

lemma lowerMap_diagonal (m k : ℕ) (f : Cfg m (k + 1) → ℂ) :
    lowerMap m k (Matrix.diagonal f) =
      Matrix.diagonal (fun T : Cfg m k => ∑ s : Fin m, ∑ S : Cfg m (k + 1),
        if (S : Fin m → ℕ) = (T : Fin m → ℕ) + Pi.single s 1 then
          (((S : Fin m → ℕ) s : ℕ) : ℂ) * f S else 0) := by
  ext T T'
  simp only [lowerMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
  rw [Matrix.diagonal_apply]
  split_ifs with hTT
  · subst hTT
    apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro S _
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp only [annih]
    split_ifs with h
    · have hx : (0:ℝ) ≤ (((S : Fin m → ℕ) s : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [Complex.star_def, Complex.conj_ofReal]
      calc ((Real.sqrt (((S : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) * f S *
            ((Real.sqrt (((S : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ)
          = ((Real.sqrt (((S : Fin m → ℕ) s : ℕ) : ℝ) *
              Real.sqrt (((S : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) * f S := by
            push_cast; ring
        _ = _ := by rw [Real.mul_self_sqrt hx]; push_cast; ring
    · simp
  · apply Finset.sum_eq_zero
    intro s _
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro S _
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp only [annih]
    split_ifs with h1 h2
    · exfalso
      apply hTT
      apply Subtype.ext
      exact add_right_cancel (h1.symm.trans h2)
    · simp
    · simp
    · simp


/-- coefficient of the diagonal matrix after `j` lowering steps. -/
def coef {m : ℕ} (Rv : Fin m → ℕ) (j : ℕ) (T : Fin m → ℕ) : ℕ :=
  j.factorial * ∏ i, (Rv i).choose (T i)

lemma step_nat (m : ℕ) (Rv : Fin m → ℕ) (T : Fin m → ℕ) (j : ℕ)
    (hsum : ∑ i, Rv i = j + 1 + ∑ i, T i) :
    ∑ s : Fin m, (T s + 1) * coef Rv j (T + Pi.single s 1 : Fin m → ℕ) = coef Rv (j + 1) T := by
  have key : ∀ s, (T s + 1) * ∏ i, (Rv i).choose ((T + Pi.single s 1 : Fin m → ℕ) i) =
      (Rv s - T s) * ∏ i, (Rv i).choose (T i) := by
    intro s
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
        ← Finset.mul_prod_erase Finset.univ (fun i => (Rv i).choose (T i)) (Finset.mem_univ s)]
    have h1 : ∏ i ∈ Finset.univ.erase s, (Rv i).choose ((T + Pi.single s 1 : Fin m → ℕ) i) =
        ∏ i ∈ Finset.univ.erase s, (Rv i).choose (T i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_erase] at hi
      simp [Pi.single_apply, hi.1]
    rw [h1]
    simp only [Pi.add_apply, Pi.single_eq_same]
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
  unfold coef
  calc ∑ s : Fin m, (T s + 1) * (j.factorial * ∏ i, (Rv i).choose ((T + Pi.single s 1 : Fin m → ℕ) i))
      = j.factorial * ∑ s : Fin m, (T s + 1) * ∏ i, (Rv i).choose ((T + Pi.single s 1 : Fin m → ℕ) i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ = j.factorial * ∑ s : Fin m, (Rv s - T s) * ∏ i, (Rv i).choose (T i) := by
        rw [Finset.sum_congr rfl (fun s _ => key s)]
    _ = j.factorial * ((∑ s : Fin m, (Rv s - T s)) * ∏ i, (Rv i).choose (T i)) := by
        rw [Finset.sum_mul]
    _ = (j + 1).factorial * ∏ i, (Rv i).choose (T i) := by
        by_cases hle : ∀ i, T i ≤ Rv i
        · rw [Finset.sum_tsub_distrib _ (fun i _ => hle i), hsum, Nat.factorial_succ]
          have : j + 1 + ∑ i, T i - ∑ i, T i = j + 1 := by omega
          rw [this]
          ring
        · push Not at hle
          obtain ⟨i, hi⟩ := hle
          have h0 : ∏ i, (Rv i).choose (T i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)
          rw [h0]
          simp

lemma fockProj_eq_diag {m n : ℕ} (R : Cfg m n) :
    fockProj R = Matrix.diagonal
      (fun T : Cfg m n => ((coef (R : Fin m → ℕ) 0 (T : Fin m → ℕ) : ℕ) : ℂ)) := by
  have hc : ∀ T : Cfg m n, ((coef (R : Fin m → ℕ) 0 (T : Fin m → ℕ) : ℕ) : ℂ) =
      if T = R then 1 else 0 := by
    intro T
    by_cases hT : T = R
    · subst hT
      simp [coef]
    · rw [if_neg hT]
      have hsumT := Finset.Nat.mem_antidiagonalTuple.mp T.2
      have hsumR := Finset.Nat.mem_antidiagonalTuple.mp R.2
      have hex : ∃ i, (R : Fin m → ℕ) i < (T : Fin m → ℕ) i := by
        by_contra hall
        push Not at hall
        have := (Finset.sum_eq_sum_iff_of_le (fun i _ => hall i)).mp (hsumT.trans hsumR.symm)
        apply hT
        apply Subtype.ext
        funext i
        exact this i (Finset.mem_univ i)
      obtain ⟨i, hi⟩ := hex
      have h0 : ∏ i, ((R : Fin m → ℕ) i).choose ((T : Fin m → ℕ) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)
      simp [coef, h0]
  ext T T'
  rw [Matrix.diagonal_apply, hc T]
  simp only [fockProj]
  by_cases hTT : T = T'
  · subst hTT
    simp
  · rw [if_neg hTT]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hTT (h1.trans h2.symm)

lemma Lpow_fock (m n : ℕ) (R : Cfg m n) :
    ∀ j k, j + k = n → ((Lop m) ^ j) (DirectSum.of (fun n => Op m n) n (fockProj R)) =
      DirectSum.of (fun n => Op m n) k (Matrix.diagonal
        (fun T : Cfg m k => ((coef (R : Fin m → ℕ) j (T : Fin m → ℕ) : ℕ) : ℂ))) := by
  intro j
  induction j with
  | zero =>
    intro k hk
    simp only [zero_add] at hk
    subst hk
    rw [pow_zero, Module.End.one_apply, fockProj_eq_diag]
  | succ j ih =>
    intro k hk
    rw [pow_succ', Module.End.mul_apply, ih (k + 1) (by omega), Lop_of_succ, lowerMap_diagonal]
    congr 2
    funext T
    have hsumR := Finset.Nat.mem_antidiagonalTuple.mp R.2
    have hsumT := Finset.Nat.mem_antidiagonalTuple.mp T.2
    have inner : ∀ s : Fin m, (∑ S : Cfg m (k + 1),
        if (S : Fin m → ℕ) = (T : Fin m → ℕ) + Pi.single s 1 then
          (((S : Fin m → ℕ) s : ℕ) : ℂ) * ((coef (R : Fin m → ℕ) j (S : Fin m → ℕ) : ℕ) : ℂ)
        else 0) = (((T : Fin m → ℕ) s + 1 : ℕ) : ℂ) *
          ((coef (R : Fin m → ℕ) j ((T : Fin m → ℕ) + Pi.single s 1) : ℕ) : ℂ) := by
      intro s
      have hmem : (T : Fin m → ℕ) + Pi.single s 1 ∈ Finset.Nat.antidiagonalTuple m (k + 1) := by
        rw [Finset.Nat.mem_antidiagonalTuple]
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, hsumT]
        simp
      rw [Fintype.sum_eq_single ⟨_, hmem⟩]
      · simp
      · intro S hS
        rw [if_neg]
        intro h
        apply hS
        exact Subtype.ext h
    rw [Finset.sum_congr rfl (fun s _ => inner s)]
    have := step_nat m (R : Fin m → ℕ) (T : Fin m → ℕ) j (by rw [hsumR, hsumT]; omega)
    exact_mod_cast this

lemma lowerFrom_fock (m n k : ℕ) (hk : k ≤ n) (R : Cfg m n) :
    lowerFrom m n k (fockProj R) = Matrix.diagonal
      (fun T : Cfg m k => ((coef (R : Fin m → ℕ) (n - k) (T : Fin m → ℕ) : ℕ) : ℂ)) := by
  unfold lowerFrom
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [DirectSum.lof_eq_of, Lpow_fock m n R (n - k) k (by omega)]
  rw [← DirectSum.lof_eq_of ℂ, DirectSum.component.lof_self]

lemma gk_fock (m n k : ℕ) (hk : k ≤ n) (R : Cfg m n) :
    gk m n k (fockProj R) = (((∑ T ∈ Finset.Nat.antidiagonalTuple m k,
      coef (R : Fin m → ℕ) (n - k) T * coef (R : Fin m → ℕ) (n - k) T : ℕ)) : ℂ) := by
  unfold gk
  rw [lowerFrom_fock m n k hk R, sq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  push_cast
  exact Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple m k)
    (fun T => ((coef (R : Fin m → ℕ) (n - k) T : ℕ) : ℂ) * ((coef (R : Fin m → ℕ) (n - k) T : ℕ) : ℂ))

lemma sum_reindex (m n k : ℕ) (hk : k ≤ n) (Rv : Fin m → ℕ) (hR : ∑ i, Rv i = n) :
    ∑ T ∈ Finset.Nat.antidiagonalTuple m k, (∏ i, (Rv i).choose (T i)) ^ 2 =
      ∑ b ∈ (Finset.Nat.antidiagonalTuple m (n - k)).filter (fun b => ∀ i, b i ≤ Rv i),
        ∏ i, (Rv i).choose (b i) ^ 2 := by
  rw [← Finset.sum_filter_of_ne (p := fun T => ∀ i, T i ≤ Rv i)]
  · apply Finset.sum_nbij' (fun T => Rv - T) (fun b => Rv - b)
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hT ⊢
      refine ⟨?_, fun i => tsub_le_self⟩
      simp only [Pi.sub_apply]
      rw [Finset.sum_tsub_distrib _ (fun i _ => hT.2 i), hR, hT.1]
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hb ⊢
      refine ⟨?_, fun i => tsub_le_self⟩
      simp only [Pi.sub_apply]
      rw [Finset.sum_tsub_distrib _ (fun i _ => hb.2 i), hR, hb.1]
      omega
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter] at hT
      funext i
      simp only [Pi.sub_apply]
      exact tsub_tsub_cancel_of_le (hT.2 i)
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter] at hb
      funext i
      simp only [Pi.sub_apply]
      exact tsub_tsub_cancel_of_le (hb.2 i)
    · intro T hT
      simp only [Finset.mem_filter] at hT
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      rw [Nat.choose_symm (hT.2 i)]
  · intro T _ hne
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hcon
    apply hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)]
    simp

theorem part1 (m n k : ℕ) (hk : k ≤ n) (R : Cfg m n) :
    gk m n k (fockProj R) =
      (((n - k).factorial : ℂ)) ^ 2 *
        ∑ b ∈ (Finset.Nat.antidiagonalTuple m (n - k)).filter
            (fun b => ∀ i, b i ≤ (R : Fin m → ℕ) i),
          ∏ i, ((Nat.choose ((R : Fin m → ℕ) i) (b i) : ℂ)) ^ 2 := by
  rw [gk_fock m n k hk R]
  have hR := Finset.Nat.mem_antidiagonalTuple.mp R.2
  have h1 : ∑ T ∈ Finset.Nat.antidiagonalTuple m k,
      coef (R : Fin m → ℕ) (n - k) T * coef (R : Fin m → ℕ) (n - k) T =
      (n - k).factorial ^ 2 * ∑ T ∈ Finset.Nat.antidiagonalTuple m k,
        (∏ i, ((R : Fin m → ℕ) i).choose (T i)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    simp only [coef]
    ring
  rw [h1, sum_reindex m n k hk _ hR]
  push_cast
  rfl

lemma card_01 (m n k : ℕ) (Rv : Fin m → ℕ) (hR : ∑ i, Rv i = n) (h01 : ∀ i, Rv i ≤ 1) :
    ((Finset.Nat.antidiagonalTuple m (n - k)).filter
      (fun b => ∀ i, b i ≤ Rv i)).card = Nat.choose n (n - k) := by
  have hSc : (Finset.univ.filter (fun i => Rv i = 1)).card = n := by
    rw [← hR, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    have := h01 i
    split_ifs with h <;> omega
  calc ((Finset.Nat.antidiagonalTuple m (n - k)).filter (fun b => ∀ i, b i ≤ Rv i)).card
      = (Finset.powersetCard (n - k) (Finset.univ.filter (fun i => Rv i = 1))).card := by
        apply Finset.card_nbij' (fun b => Finset.univ.filter (fun i => b i = 1))
          (fun A => fun i => if i ∈ A then 1 else 0)
        · intro b hb
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hb
          simp only [Finset.mem_coe, Finset.mem_powersetCard]
          constructor
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            have := hb.2 i
            have := h01 i
            omega
          · rw [← hb.1, Finset.card_filter]
            apply Finset.sum_congr rfl
            intro i _
            have := hb.2 i
            have := h01 i
            split_ifs with h <;> omega
        · intro A hA
          simp only [Finset.mem_coe, Finset.mem_powersetCard] at hA
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
          constructor
          · rw [Finset.sum_boole]
            simp [hA.2]
          · intro i
            split_ifs with h
            · have := hA.1 h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
              omega
            · exact Nat.zero_le _
        · intro b hb
          simp only [Finset.mem_coe, Finset.mem_filter] at hb
          funext i
          have := hb.2 i
          have := h01 i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> omega
        · intro A _
          ext i
          simp
    _ = Nat.choose n (n - k) := by rw [Finset.card_powersetCard, hSc]

theorem part2 (m n k : ℕ) (hk : k ≤ n) (R : Cfg m n) (h01 : ∀ i, (R : Fin m → ℕ) i ≤ 1) :
    gk m n k (fockProj R) = (((n - k).factorial : ℂ)) ^ 2 * (Nat.choose n (n - k) : ℂ) := by
  rw [part1 m n k hk R]
  congr 1
  have hterm : ∀ b ∈ (Finset.Nat.antidiagonalTuple m (n - k)).filter
      (fun b => ∀ i, b i ≤ (R : Fin m → ℕ) i),
      ∏ i, ((Nat.choose ((R : Fin m → ℕ) i) (b i) : ℂ)) ^ 2 = 1 := by
    intro b hb
    simp only [Finset.mem_filter] at hb
    apply Finset.prod_eq_one
    intro i _
    have h1 := h01 i
    have h2 := hb.2 i
    have : Nat.choose ((R : Fin m → ℕ) i) (b i) = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
      · rw [h] at h2 ⊢
        have : b i = 0 := by omega
        rw [this]
        rfl
      · rw [h] at h2 ⊢
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h' | h' <;> rw [h'] <;> rfl
    rw [this]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_01 m n k (R : Fin m → ℕ) (Finset.Nat.mem_antidiagonalTuple.mp R.2) h01]

theorem part3 (m n k : ℕ) (hk : k ≤ n) (R : Cfg m n) (i : Fin m)
    (hRi : (R : Fin m → ℕ) = Pi.single i n) :
    gk m n k (fockProj R) = (((n - k).factorial : ℂ)) ^ 2 * (Nat.choose n (n - k) : ℂ) ^ 2 := by
  rw [part1 m n k hk R]
  congr 1
  have hset : (Finset.Nat.antidiagonalTuple m (n - k)).filter
      (fun b => ∀ j, b j ≤ (R : Fin m → ℕ) j) = {Pi.single i (n - k)} := by
    ext b
    simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton, hRi]
    constructor
    · rintro ⟨hsum, hle⟩
      have hb0 : ∀ j, j ≠ i → b j = 0 := by
        intro j hj
        have := hle j
        simp only [Pi.single_apply, hj, if_false] at this
        omega
      have hbi : b i = n - k := by
        rw [← hsum, Finset.sum_eq_single i (fun j _ hj => hb0 j hj) (by simp)]
      funext j
      by_cases hj : j = i
      · subst hj
        rw [hbi]
        simp
      · rw [hb0 j hj]
        simp [Pi.single_apply, hj]
    · rintro rfl
      refine ⟨?_, ?_⟩
      · simp
      · intro j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [Pi.single_apply, hj]
  rw [hset, Finset.sum_singleton]
  rw [Fintype.prod_eq_single i]
  · simp [hRi]
  · intro j hj
    simp [hRi, Pi.single_apply, hj]

end Lemma4Aux

theorem solution (m n k : ℕ) (hk : k ≤ n) (R : Cfg m n) :
    gk m n k (fockProj R) =
      (((n - k).factorial : ℂ)) ^ 2 *
        ∑ b ∈ (Finset.Nat.antidiagonalTuple m (n - k)).filter
            (fun b => ∀ i, b i ≤ (R : Fin m → ℕ) i),
          ∏ i, ((Nat.choose ((R : Fin m → ℕ) i) (b i) : ℂ)) ^ 2 ∧
    ((∀ i, (R : Fin m → ℕ) i ≤ 1) →
      gk m n k (fockProj R) =
        (((n - k).factorial : ℂ)) ^ 2 * (Nat.choose n (n - k) : ℂ)) ∧
    (∀ i : Fin m, (R : Fin m → ℕ) = Pi.single i n →
      gk m n k (fockProj R) =
        (((n - k).factorial : ℂ)) ^ 2 * (Nat.choose n (n - k) : ℂ) ^ 2) :=
  ⟨Lemma4Aux.part1 m n k hk R, fun h => Lemma4Aux.part2 m n k hk R h,
    fun i h => Lemma4Aux.part3 m n k hk R i h⟩

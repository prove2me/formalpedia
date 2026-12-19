-- Prove2me | solution 1 for AutobidInapprox.thm49_clause_19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:40:05.420231+00:00
-- url     : https://prove2.me/submissions/af2b6422-fcaa-4367-abaa-4e22df8c860f

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_96.hex_3b.Thm_AutobidInapprox_thm49_clause_tail
import Theorems.hex_5d.hex_58.Thm_AutobidInapprox_thm49_clause_accounting
import Theorems.hex_8d.hex_b7.Thm_AutobidInapprox_clause_win_average
import Theorems.hex_ab.hex_8e.Thm_AutobidInapprox_clause_win_average_noswitch
import Theorems.hex_00.hex_92.Thm_AutobidInapprox_clause_win_average_shorttail

noncomputable section
open Classical
open AutobidInapprox

theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε α β μ c s : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hεM : 1 + ε < M) (hμε : μ = ε ^ 2) (hμ : μ < 1) (hβε : β ≤ ε ^ 2) (hα : 0 ≤ α) (hs : 0 < s)
    (hcs : 1 + c * s = (1 + ε) / (1 - μ))
    (hcM : 1 ≤ (1 + s) * (1 + ε) - (1 + ε) / M) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hresp : (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x)
    (h3 : ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
      α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
        ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
      min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i)
    (C : ι) :
    (T : ℝ) - (1 + s) * ∑ τ ∈ Finset.Icc 1 T,
          (wcspInstance d L ι cl η M K ε).highestOther (m τ) (Sum.inr (C, 0)) (Sum.inr (C, 0))
        - ((1 + s) * (1 + ε) - (1 + ε) / M - 1 + 2 * ε + α) * T - 1 ≤
      ∑ τ ∈ Finset.Icc 1 T, x τ (Sum.inr (C, 0)) (Sum.inr (C, 1)) := by
  set I := wcspInstance d L ι cl η M K ε with hIdef
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hseq := hresp.1
  have hT1 : 1 ≤ T := hseq.1
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  set X : ℕ → ℝ := fun τ => x τ (Sum.inr (C, 0)) (Sum.inr (C, 1)) with hXdef
  set P : ℕ → ℝ := fun τ => I.highestOther (m τ) (Sum.inr (C, 0)) (Sum.inr (C, 0)) with hPdef
  have hx0 : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ X τ := fun τ hτ => ((hseq.2.1 τ hτ).2.1 _ _).1
  have hx1 : ∀ τ ∈ Finset.Icc 1 T, X τ ≤ 1 := fun τ hτ => ((hseq.2.1 τ hτ).2.1 _ _).2
  have hp0 : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ P τ := fun τ _ =>
    (Finset.le_fold_max _).2 (Or.inl le_rfl)
  have hsumP : 0 ≤ ∑ τ ∈ Finset.Icc 1 T, P τ := Finset.sum_nonneg hp0
  have hsumX : 0 ≤ ∑ τ ∈ Finset.Icc 1 T, X τ := Finset.sum_nonneg hx0
  have hcm1 : 0 ≤ (1 + s) * (1 + ε) - (1 + ε) / M - 1 := by linarith
  have hPs : 0 ≤ (1 + s) * ∑ τ ∈ Finset.Icc 1 T, P τ := by
    apply mul_nonneg _ hsumP; linarith
  have hcT : 0 ≤ ((1 + s) * (1 + ε) - (1 + ε) / M - 1) * T := by positivity
  have hεT : 0 ≤ 2 * ε * T := by positivity
  have hαT : 0 ≤ α * T := by positivity
  -- (20) at a round where the ratio is below `1 + s`
  have h20_of : ∀ t, 1 ≤ t → t ≤ T →
      I.ratio m x (Sum.inr (C, 0)) t < ENNReal.ofReal (1 + s) →
      (1 + ε) * t + (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 t, X τ <
        (1 + s) * (∑ τ ∈ Finset.Icc 1 t, P τ + (1 + ε) * ∑ τ ∈ Finset.Icc 1 t, X τ) := by
    intro t ht1 htT hlt
    obtain ⟨hV, hPay⟩ := thm49_clause_accounting d L ι cl η M K ε β hη hK hM1 hε T m x hseq C t htT
    have hxt : 0 ≤ ∑ τ ∈ Finset.Icc 1 t, X τ := Finset.sum_nonneg (fun τ hτ => hx0 τ (by
      simp only [Finset.mem_Icc] at hτ ⊢; omega))
    have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    have hVpos : 0 < I.cumValue x (Sum.inr (C, 0)) t := by
      rw [hV]
      have : 0 ≤ (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 t, X τ := by positivity
      nlinarith
    unfold Instance.ratio at hlt
    by_cases hP0 : I.cumPayment m x (Sum.inr (C, 0)) t ≤ 0
    · rw [ENNReal.ofReal_of_nonpos hP0, ENNReal.div_zero (by simp [hVpos])] at hlt
      exact absurd hlt (not_top_lt)
    · push_neg at hP0
      rw [← ENNReal.ofReal_div_of_pos hP0, ENNReal.ofReal_lt_ofReal_iff (by linarith),
        div_lt_iff₀ hP0] at hlt
      rw [hV] at hlt
      have hs1 : 0 < 1 + s := by linarith
      calc (1 + ε) * t + (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 t, X τ
          < (1 + s) * I.cumPayment m x (Sum.inr (C, 0)) t := by linarith
        _ ≤ (1 + s) * (∑ τ ∈ Finset.Icc 1 t, P τ + (1 + ε) * ∑ τ ∈ Finset.Icc 1 t, X τ) :=
          mul_le_mul_of_nonneg_left hPay hs1.le
  by_cases hTS : I.ratio m x (Sum.inr (C, 0)) T < ENNReal.ofReal (1 + s)
  · -- (20) holds at the last round: the contrary case
    have h := clause_win_average_noswitch ε s M T X P hx1 hε.le hcM (h20_of T hT1 le_rfl hTS)
    linarith
  set S := (Finset.Icc 1 T).filter
    (fun τ => I.ratio m x (Sum.inr (C, 0)) τ < ENNReal.ofReal (1 + s)) with hSdef
  by_cases hS : S.Nonempty
  · set t₀ := S.max' hS with ht₀def
    have ht₀S : t₀ ∈ S := S.max'_mem hS
    have ht₀max : ∀ τ ∈ S, τ ≤ t₀ := fun τ hτ => S.le_max' τ hτ
    rw [hSdef, Finset.mem_filter, Finset.mem_Icc] at ht₀S
    obtain ⟨⟨ht₀1, ht₀T⟩, ht₀lt⟩ := ht₀S
    have ht₀ne : t₀ ≠ T := fun h => hTS (h ▸ ht₀lt)
    have ht₀T' : t₀ + 1 ≤ T := by omega
    have h20 := h20_of t₀ ht₀1 ht₀T ht₀lt
    by_cases hlong : α * (T : ℝ) < (T : ℝ) - ((t₀ + 1 : ℕ) : ℝ)
    · have hr : ∀ τ ∈ Finset.Icc (t₀ + 1) (T - 1),
          ENNReal.ofReal (1 + s) ≤ I.ratio m x (Sum.inr (C, 0)) τ := by
        intro τ hτ
        by_contra hcon
        push_neg at hcon
        have hτS : τ ∈ S := by
          rw [hSdef, Finset.mem_filter, Finset.mem_Icc]
          simp only [Finset.mem_Icc] at hτ
          exact ⟨⟨by omega, by omega⟩, hcon⟩
        have := ht₀max τ hτS
        simp only [Finset.mem_Icc] at hτ
        omega
      have htail := (thm49_clause_tail d L ι cl η M K ε α β μ c s hη hK hε hεM
        (by rw [hμε]; positivity) hμ hα hs hcs T m x hresp h3 C (t₀ + 1)
        (Finset.mem_Icc.2 ⟨by omega, ht₀T'⟩) hlong hr).2 hμε hβε
      have h := clause_win_average ε s M t₀ T X P ht₀T' hx0 hx1 hp0 hε.le hs.le hcM h20 htail
      linarith
    · push_neg at hlong
      have hshort : (T : ℝ) - t₀ - 1 ≤ α * T := by push_cast at hlong; linarith
      have h := clause_win_average_shorttail ε s M α t₀ T X P ht₀T hx0 hx1 hp0 hε.le hs.le hcM
        h20 hshort
      linarith
  · -- the ratio never drops below `1 + s`
    have hall : ∀ τ ∈ Finset.Icc 1 T, ENNReal.ofReal (1 + s) ≤ I.ratio m x (Sum.inr (C, 0)) τ := by
      intro τ hτ
      by_contra hcon
      push_neg at hcon
      exact hS ⟨τ, by rw [hSdef, Finset.mem_filter]; exact ⟨hτ, hcon⟩⟩
    by_cases hlong : α * (T : ℝ) < (T : ℝ) - ((1 : ℕ) : ℝ)
    · have hr : ∀ τ ∈ Finset.Icc 1 (T - 1),
          ENNReal.ofReal (1 + s) ≤ I.ratio m x (Sum.inr (C, 0)) τ := fun τ hτ =>
        hall τ (by simp only [Finset.mem_Icc] at hτ ⊢; omega)
      have htail := (thm49_clause_tail d L ι cl η M K ε α β μ c s hη hK hε hεM
        (by rw [hμε]; positivity) hμ hα hs hcs T m x hresp h3 C 1
        (Finset.mem_Icc.2 ⟨le_rfl, hT1⟩) hlong hr).2 hμε hβε
      have hcard : ∑ τ ∈ Finset.Icc (1 + 1) T, (1 - X τ) =
          ((T : ℝ) - 1) - ∑ τ ∈ Finset.Icc (1 + 1) T, X τ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        rw [show T + 1 - (1 + 1) = T - 1 by omega, Nat.cast_sub hT1]
        simp
      have hsub : ∑ τ ∈ Finset.Icc (1 + 1) T, X τ ≤ ∑ τ ∈ Finset.Icc 1 T, X τ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun τ hτ => by simp only [Finset.mem_Icc] at hτ ⊢; omega)
          (fun τ hτ _ => hx0 τ hτ)
      change ∑ τ ∈ Finset.Icc (1 + 1) T, (1 - X τ) ≤ 2 * ε * T at htail
      linarith
    · push_neg at hlong
      push_cast at hlong
      linarith

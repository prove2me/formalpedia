-- Prove2me | solution 1 for MixedPB.theorem_2_case_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:47:01.745775+00:00
-- url     : https://prove2.me/submissions/e4230048-a7af-489b-9347-3d2b33cafae0

import Theorems.hex_83.hex_ea.Thm_MixedPB_value_based_payment_le_satisfaction_div
import Theorems.hex_27.hex_6b.Thm_MixedPB_mes_ejr_plus_core_individual

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_MES : ℝ) (P₀ : Finset P) (π b : Fin n → ℝ) (vstar β : ℝ)
    (hVB : IsValueBasedPayment I I.cost B_MES P₀ π vstar)
    (hb0 : ∀ i, 0 ≤ b i) (hend : ∀ i, β ≤ π i + b i)
    (u : MESState n P) (hrun : MESRun I I.cost ⟨P₀, b⟩ u) (hterm : MESTerminal I u)
    (p : P) (hp : p ∉ u.chosen) (hcase : ((supporters I p).card : ℝ) ≤ vstar)
    (N' : Finset (Fin n)) (hne : N'.Nonempty) (hN' : N' ⊆ supporters I p)
    (hviol : ∀ i ∈ N', voterSatisfaction I I.cost i u.chosen + I.cost p ≤ (N'.card : ℝ) * β) :
    False := by
  obtain ⟨hμ, -, rfl⟩ := hVB
  have hk : (0 : ℝ) < N'.card := by exact_mod_cast hne.card_pos
  have hkp : (N'.card : ℝ) ≤ (supporters I p).card := by exact_mod_cast Finset.card_le_card hN'
  have hv : 0 < vstar := by linarith
  refine MixedPB.mes_ejr_plus_core_individual I P₀ b hb0 u hrun hterm p hp N' hne hN' ?_
  intro i hi
  have h1 := MixedPB.value_based_payment_le_satisfaction_div I I.cost P₀ vstar hμ hv i
  have hs0 : 0 ≤ voterSatisfaction I I.cost i P₀ :=
    Finset.sum_nonneg fun q _ => by split_ifs <;> simp [(I.cost_pos q).le]
  have h2 : voterSatisfaction I I.cost i P₀ / vstar ≤
      voterSatisfaction I I.cost i P₀ / (N'.card : ℝ) :=
    div_le_div_of_nonneg_left hs0 hk (by linarith)
  have h3 : (N'.card : ℝ) * valueBasedPayment I I.cost P₀ vstar i ≤
      voterSatisfaction I I.cost i P₀ := by
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hk.le
    rwa [mul_div_cancel₀ _ hk.ne'] at this
  have h4 := hviol i hi
  have h5 := hend i
  nlinarith

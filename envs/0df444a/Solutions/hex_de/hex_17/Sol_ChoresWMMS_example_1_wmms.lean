-- Prove2me | solution 1 for ChoresWMMS.example_1_wmms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:31:23.089977+00:00
-- url     : https://prove2.me/submissions/1b20184a-0cc6-4ca6-8aa0-344fcda6689f

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS
namespace EX1

open Finset

theorem cost_two (I : Instance (Fin 2) (Fin 2)) (i j : Fin 2) (A : Fin 2 → Fin 2) :
    I.cost i (bundle A j) = (if A 0 = j then I.v i 0 else 0) + (if A 1 = j then I.v i 1 else 0) := by
  unfold Instance.cost bundle
  rw [Finset.sum_filter, Fin.sum_univ_two]

theorem unf_ge (I : Instance (Fin 2) (Fin 2)) (i : Fin 2) (A : Fin 2 → Fin 2) (j : Fin 2) :
    I.cost i (bundle A j) / I.w j ≤ unfairness I i A :=
  Finset.le_sup' (fun j => I.cost i (bundle A j) / I.w j) (Finset.mem_univ j)

theorem unf_le (I : Instance (Fin 2) (Fin 2)) (i : Fin 2) (A : Fin 2 → Fin 2) (c : ℝ)
    (h : ∀ j, I.cost i (bundle A j) / I.w j ≤ c) : unfairness I i A ≤ c :=
  Finset.sup'_le _ _ (fun j _ => h j)

theorem wmms_eq (I : Instance (Fin 2) (Fin 2)) (i : Fin 2) (c : ℝ) (A₀ : Fin 2 → Fin 2)
    (hup : unfairness I i A₀ ≤ c) (hlow : ∀ A, c ≤ unfairness I i A) :
    WMMS I i = I.w i * c := by
  unfold WMMS
  congr 1
  exact le_antisymm (le_trans (Finset.inf'_le _ (Finset.mem_univ A₀)) hup)
    (Finset.le_inf' _ _ (fun A _ => hlow A))


theorem fin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

end EX1
end ChoresWMMS

open ChoresWMMS ChoresWMMS.EX1 in
theorem solution (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 3) :
    (WMMS (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : Instance (Fin 2) (Fin 2)) 0 = 1 - ε ∧
     WMMS (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : Instance (Fin 2) (Fin 2)) 1 = ε ∧
     ∀ A : Fin 2 → Fin 2,
       IsApproxWMMS (⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ : Instance (Fin 2) (Fin 2)) 1 A ↔
         A 0 = 0 ∧ A 1 = 1) ∧
    (WMMS (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : Instance (Fin 2) (Fin 2)) 0 = 1 ∧
     WMMS (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : Instance (Fin 2) (Fin 2)) 1 = ε / (1 - ε) ∧
     IsApproxWMMS (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : Instance (Fin 2) (Fin 2)) 1 (fun _ => 0) ∧
     ∀ (α : ℝ) (A : Fin 2 → Fin 2), α * (ε / (1 - ε)) < 1 / 2 →
       IsApproxWMMS (⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ : Instance (Fin 2) (Fin 2)) α A →
         ∀ e, A e = 0) := by
  have hε1 : 0 < 1 - ε := by linarith
  set IL : Instance (Fin 2) (Fin 2) := ⟨![1 - ε, ε], fun _ e => ![1 - ε, ε] e⟩ with hIL
  set IR : Instance (Fin 2) (Fin 2) := ⟨![1 - ε, ε], fun _ _ => 1 / 2⟩ with hIR
  have hw0 : ∀ I : Instance (Fin 2) (Fin 2), I.w = ![1 - ε, ε] → I.w 0 = 1 - ε := by
    intro I h; rw [h]; rfl
  -- left profile
  have hL : ∀ i : Fin 2, unfairness IL i (![0, 1]) ≤ 1 ∧ ∀ A, 1 ≤ unfairness IL i A := by
    intro i
    constructor
    · apply unf_le; intro j
      rcases fin2 j with rfl | rfl <;>
        simp [cost_two, IL] <;> (first | (norm_num; done) | (rw [div_self (by linarith)]; done) | ((rw [div_self (by linarith)]; norm_num); done) | ((rw [le_div_iff₀ (by linarith)]; linarith); done) | ((rw [one_le_inv₀ (by linarith)]; linarith); done) | ((rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((apply inv_nonneg.mpr; linarith); done) | ((field_simp; linarith); done) | ((field_simp; nlinarith); done) | ((rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done) | ((rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith); done) | ((rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith); done) | ((apply div_nonneg <;> linarith); done) | ((norm_num; rw [le_div_iff₀ (by linarith)]; linarith); done) | ((norm_num; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((norm_num; rw [one_le_inv₀ (by linarith)]; linarith); done) | ((norm_num; rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done))
    · intro A
      rcases fin2 (A 0) with h0' | h0' <;> rcases fin2 (A 1) with h1' | h1'
      · have := unf_ge IL i A 0
        simp [cost_two, IL, h0', h1'] at this
        refine le_trans ?_ this
        (first | (norm_num; done) | (rw [div_self (by linarith)]; done) | ((rw [div_self (by linarith)]; norm_num); done) | ((rw [le_div_iff₀ (by linarith)]; linarith); done) | ((rw [one_le_inv₀ (by linarith)]; linarith); done) | ((rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((apply inv_nonneg.mpr; linarith); done) | ((field_simp; linarith); done) | ((field_simp; nlinarith); done) | ((rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done) | ((rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith); done) | ((rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith); done) | ((apply div_nonneg <;> linarith); done) | ((norm_num; rw [le_div_iff₀ (by linarith)]; linarith); done) | ((norm_num; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((norm_num; rw [one_le_inv₀ (by linarith)]; linarith); done) | ((norm_num; rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done))
      · have := unf_ge IL i A 0
        simp [cost_two, IL, h0', h1'] at this
        refine le_trans ?_ this
        (first | (norm_num; done) | (rw [div_self (by linarith)]; done) | ((rw [div_self (by linarith)]; norm_num); done) | ((rw [le_div_iff₀ (by linarith)]; linarith); done) | ((rw [one_le_inv₀ (by linarith)]; linarith); done) | ((rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((apply inv_nonneg.mpr; linarith); done) | ((field_simp; linarith); done) | ((field_simp; nlinarith); done) | ((rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done) | ((rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith); done) | ((rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith); done) | ((apply div_nonneg <;> linarith); done) | ((norm_num; rw [le_div_iff₀ (by linarith)]; linarith); done) | ((norm_num; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((norm_num; rw [one_le_inv₀ (by linarith)]; linarith); done) | ((norm_num; rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done))
      · have := unf_ge IL i A 1
        simp [cost_two, IL, h0', h1'] at this
        refine le_trans ?_ this
        (first | (norm_num; done) | (rw [div_self (by linarith)]; done) | ((rw [div_self (by linarith)]; norm_num); done) | ((rw [le_div_iff₀ (by linarith)]; linarith); done) | ((rw [one_le_inv₀ (by linarith)]; linarith); done) | ((rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((apply inv_nonneg.mpr; linarith); done) | ((field_simp; linarith); done) | ((field_simp; nlinarith); done) | ((rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done) | ((rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith); done) | ((rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith); done) | ((apply div_nonneg <;> linarith); done) | ((norm_num; rw [le_div_iff₀ (by linarith)]; linarith); done) | ((norm_num; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((norm_num; rw [one_le_inv₀ (by linarith)]; linarith); done) | ((norm_num; rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done))
      · have := unf_ge IL i A 1
        simp [cost_two, IL, h0', h1'] at this
        refine le_trans ?_ this
        (first | (norm_num; done) | (rw [div_self (by linarith)]; done) | ((rw [div_self (by linarith)]; norm_num); done) | ((rw [le_div_iff₀ (by linarith)]; linarith); done) | ((rw [one_le_inv₀ (by linarith)]; linarith); done) | ((rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((apply inv_nonneg.mpr; linarith); done) | ((field_simp; linarith); done) | ((field_simp; nlinarith); done) | ((rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done) | ((rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith); done) | ((rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith); done) | ((apply div_nonneg <;> linarith); done) | ((norm_num; rw [le_div_iff₀ (by linarith)]; linarith); done) | ((norm_num; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((norm_num; rw [one_le_inv₀ (by linarith)]; linarith); done) | ((norm_num; rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done))
  have hWL0 : WMMS IL 0 = 1 - ε := by
    rw [wmms_eq IL 0 1 _ (hL 0).1 (hL 0).2]; simp [IL]
  have hWL1 : WMMS IL 1 = ε := by
    rw [wmms_eq IL 1 1 _ (hL 1).1 (hL 1).2]; simp [IL]
  -- right profile
  have hvR : ∀ i e, IR.v i e = 1 / 2 := fun _ _ => rfl
  have hwR0 : IR.w 0 = 1 - ε := rfl
  have hwR1 : IR.w 1 = ε := rfl
  have hR : ∀ i : Fin 2, unfairness IR i (fun _ => 0) ≤ 1 / (1 - ε) ∧
      ∀ A, 1 / (1 - ε) ≤ unfairness IR i A := by
    intro i
    constructor
    · apply unf_le; intro j
      rcases fin2 j with rfl | rfl
      · simp [cost_two, IR]; (first | (norm_num; done) | (rw [div_self (by linarith)]; done) | ((rw [div_self (by linarith)]; norm_num); done) | ((rw [le_div_iff₀ (by linarith)]; linarith); done) | ((rw [one_le_inv₀ (by linarith)]; linarith); done) | ((rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((apply inv_nonneg.mpr; linarith); done) | ((field_simp; linarith); done) | ((field_simp; nlinarith); done) | ((rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done) | ((rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith); done) | ((rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith); done) | ((apply div_nonneg <;> linarith); done) | ((norm_num; rw [le_div_iff₀ (by linarith)]; linarith); done) | ((norm_num; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((norm_num; rw [one_le_inv₀ (by linarith)]; linarith); done) | ((norm_num; rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done))
      · simp [cost_two, IR]; (first | (norm_num; done) | (rw [div_self (by linarith)]; done) | ((rw [div_self (by linarith)]; norm_num); done) | ((rw [le_div_iff₀ (by linarith)]; linarith); done) | ((rw [one_le_inv₀ (by linarith)]; linarith); done) | ((rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((apply inv_nonneg.mpr; linarith); done) | ((field_simp; linarith); done) | ((field_simp; nlinarith); done) | ((rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done) | ((rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith); done) | ((rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith); done) | ((apply div_nonneg <;> linarith); done) | ((norm_num; rw [le_div_iff₀ (by linarith)]; linarith); done) | ((norm_num; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((norm_num; rw [one_le_inv₀ (by linarith)]; linarith); done) | ((norm_num; rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done))
    · intro A
      rcases fin2 (A 0) with h0' | h0' <;> rcases fin2 (A 1) with h1' | h1'
      · have := unf_ge IR i A 0
        simp [cost_two, hvR, hwR0, hwR1, h0', h1'] at this
        refine le_trans ?_ this
        (first | (norm_num; done) | (rw [div_self (by linarith)]; done) | ((rw [div_self (by linarith)]; norm_num); done) | ((rw [le_div_iff₀ (by linarith)]; linarith); done) | ((rw [one_le_inv₀ (by linarith)]; linarith); done) | ((rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((apply inv_nonneg.mpr; linarith); done) | ((field_simp; linarith); done) | ((field_simp; nlinarith); done) | ((rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done) | ((rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith); done) | ((rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith); done) | ((apply div_nonneg <;> linarith); done) | ((norm_num; rw [le_div_iff₀ (by linarith)]; linarith); done) | ((norm_num; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((norm_num; rw [one_le_inv₀ (by linarith)]; linarith); done) | ((norm_num; rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done))
      · have := unf_ge IR i A 1
        simp [cost_two, hvR, hwR0, hwR1, h0', h1'] at this
        refine le_trans ?_ this
        (first | (norm_num; done) | (rw [div_self (by linarith)]; done) | ((rw [div_self (by linarith)]; norm_num); done) | ((rw [le_div_iff₀ (by linarith)]; linarith); done) | ((rw [one_le_inv₀ (by linarith)]; linarith); done) | ((rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((apply inv_nonneg.mpr; linarith); done) | ((field_simp; linarith); done) | ((field_simp; nlinarith); done) | ((rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done) | ((rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith); done) | ((rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith); done) | ((apply div_nonneg <;> linarith); done) | ((norm_num; rw [le_div_iff₀ (by linarith)]; linarith); done) | ((norm_num; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((norm_num; rw [one_le_inv₀ (by linarith)]; linarith); done) | ((norm_num; rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done))
      · have := unf_ge IR i A 1
        simp [cost_two, hvR, hwR0, hwR1, h0', h1'] at this
        refine le_trans ?_ this
        (first | (norm_num; done) | (rw [div_self (by linarith)]; done) | ((rw [div_self (by linarith)]; norm_num); done) | ((rw [le_div_iff₀ (by linarith)]; linarith); done) | ((rw [one_le_inv₀ (by linarith)]; linarith); done) | ((rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((apply inv_nonneg.mpr; linarith); done) | ((field_simp; linarith); done) | ((field_simp; nlinarith); done) | ((rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done) | ((rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith); done) | ((rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith); done) | ((apply div_nonneg <;> linarith); done) | ((norm_num; rw [le_div_iff₀ (by linarith)]; linarith); done) | ((norm_num; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((norm_num; rw [one_le_inv₀ (by linarith)]; linarith); done) | ((norm_num; rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done))
      · have := unf_ge IR i A 1
        simp [cost_two, hvR, hwR0, hwR1, h0', h1'] at this
        refine le_trans ?_ this
        (first | (norm_num; done) | (rw [div_self (by linarith)]; done) | ((rw [div_self (by linarith)]; norm_num); done) | ((rw [le_div_iff₀ (by linarith)]; linarith); done) | ((rw [one_le_inv₀ (by linarith)]; linarith); done) | ((rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((apply inv_nonneg.mpr; linarith); done) | ((field_simp; linarith); done) | ((field_simp; nlinarith); done) | ((rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done) | ((rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith); done) | ((rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith); done) | ((apply div_nonneg <;> linarith); done) | ((norm_num; rw [le_div_iff₀ (by linarith)]; linarith); done) | ((norm_num; rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith); done) | ((norm_num; rw [one_le_inv₀ (by linarith)]; linarith); done) | ((norm_num; rw [inv_le_inv₀ (by linarith) (by linarith)]; linarith); done))
  have hWR0 : WMMS IR 0 = 1 := by
    rw [wmms_eq IR 0 _ _ (hR 0).1 (hR 0).2]; simp [IR]; field_simp
  have hWR1 : WMMS IR 1 = ε / (1 - ε) := by
    rw [wmms_eq IR 1 _ _ (hR 1).1 (hR 1).2]; simp [IR]; field_simp
  refine ⟨⟨hWL0, hWL1, ?_⟩, ⟨hWR0, hWR1, ?_, ?_⟩⟩
  · intro A
    constructor
    · intro hA
      have hA0 := hA 0
      have hA1 := hA 1
      rw [hWL0, cost_two] at hA0
      rw [hWL1, cost_two] at hA1
      rcases fin2 (A 0) with h0' | h0' <;> rcases fin2 (A 1) with h1' | h1'
      · simp [IL, h0', h1'] at hA0; linarith
      · exact ⟨h0', h1'⟩
      · simp [IL, h0', h1'] at hA1; linarith
      · simp [IL, h0', h1'] at hA1; linarith
    · rintro ⟨h0', h1'⟩ i
      rcases fin2 i with rfl | rfl
      · rw [hWL0, cost_two]; simp [IL, h0', h1']
      · rw [hWL1, cost_two]; simp [IL, h0', h1']
  · intro i
    rcases fin2 i with rfl | rfl
    · rw [hWR0, cost_two]; simp [IR]; norm_num
    · rw [hWR1, cost_two]; simp [IR]; positivity
  · intro α A hα hA e
    have hA1 := hA 1
    rw [hWR1, cost_two] at hA1
    by_contra hne
    have he : A e = 1 := (fin2 (A e)).resolve_left hne
    rcases fin2 e with rfl | rfl
    · have : (1:ℝ) / 2 ≤ (if A 0 = 1 then IR.v 1 0 else 0) + (if A 1 = 1 then IR.v 1 1 else 0) := by
        rw [if_pos he]; split_ifs <;> simp [IR] <;> norm_num
      linarith
    · have : (1:ℝ) / 2 ≤ (if A 0 = 1 then IR.v 1 0 else 0) + (if A 1 = 1 then IR.v 1 1 else 0) := by
        rw [if_pos he]; split_ifs <;> simp [IR] <;> norm_num
      linarith

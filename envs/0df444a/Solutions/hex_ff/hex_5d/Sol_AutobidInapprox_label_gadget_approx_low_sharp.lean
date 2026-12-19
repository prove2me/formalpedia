-- Prove2me | solution 1 for AutobidInapprox.label_gadget_approx_low_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:15:01.599671+00:00
-- url     : https://prove2.me/submissions/e2398276-2832-481b-ba39-914d76fd72cb

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem lgs_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c := by
  classical
  exact (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem lgs_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j := by
  classical
  exact (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

noncomputable def lgsx : Fin 2 → Option (Fin 2) → ℝ := fun σ j =>
  match j with
  | none => 1 / 2
  | some σ' => if σ = σ' then 1 else 0

theorem lgs_val_none (M K : ℝ) (σ : Fin 2) : (labelGadget (Fin 2) 1 M K).val σ none = K := by
  simp [labelGadget]

theorem lgs_val_self (M K : ℝ) (σ : Fin 2) :
    (labelGadget (Fin 2) 1 M K).val σ (some σ) = M := by
  simp [labelGadget]

theorem lgs_val_ne (M K : ℝ) {σ σ' : Fin 2} (h : σ ≠ σ') :
    (labelGadget (Fin 2) 1 M K).val σ (some σ') = 1 := by
  simp [labelGadget, h]

theorem lgs_bid (M K t : ℝ) (σ : Fin 2) (j : Option (Fin 2)) :
    (labelGadget (Fin 2) 1 M K).bid (fun _ => t) σ j = t * (labelGadget (Fin 2) 1 M K).val σ j :=
  rfl

theorem lgs_other (σ : Fin 2) : ∃ σ', σ' ≠ σ ∧ ∀ τ, τ ≠ σ → τ = σ' := by
  fin_cases σ
  · exact ⟨1, by decide, fun τ h => by fin_cases τ <;> simp_all⟩
  · exact ⟨0, by decide, fun τ h => by fin_cases τ <;> simp_all⟩

theorem lgs_ho_none (M K t : ℝ) (hK : 0 < K) (ht : 0 ≤ t) (σ : Fin 2) :
    (labelGadget (Fin 2) 1 M K).highestOther (fun _ => t) σ none = t * K := by
  obtain ⟨σ', hne, hu⟩ := lgs_other σ
  apply le_antisymm
  · apply lgs_ho_le _ _ σ none (by positivity)
    intro i' _
    rw [lgs_bid, lgs_val_none]
  · have := lgs_bid_le_ho (labelGadget (Fin 2) 1 M K) (fun _ => t) hne none
    rwa [lgs_bid, lgs_val_none] at this

theorem lgs_ho_own (M K t : ℝ) (ht : 0 ≤ t) (σ : Fin 2) :
    (labelGadget (Fin 2) 1 M K).highestOther (fun _ => t) σ (some σ) = t := by
  obtain ⟨σ', hne, hu⟩ := lgs_other σ
  apply le_antisymm
  · apply lgs_ho_le _ _ σ (some σ) ht
    intro i' hi'
    rw [lgs_bid, lgs_val_ne M K hi', mul_one]
  · have := lgs_bid_le_ho (labelGadget (Fin 2) 1 M K) (fun _ => t) hne (some σ)
    rwa [lgs_bid, lgs_val_ne M K hne, mul_one] at this

theorem lgs_sum (f : Option (Fin 2) → ℝ) :
    ∑ j, f j = f none + f (some 0) + f (some 1) := by
  rw [Fintype.sum_option, Fin.sum_univ_two]; ring

theorem lgs_pay (M K t : ℝ) (hK : 0 < K) (ht : 0 ≤ t) (σ : Fin 2) :
    ∑ j, lgsx σ j * (labelGadget (Fin 2) 1 M K).highestOther (fun _ => t) σ j =
      t * (K / 2 + 1) := by
  have hn := lgs_ho_none M K t hK ht σ
  have ho := lgs_ho_own M K t ht σ
  rw [lgs_sum]
  fin_cases σ
  · simp only [Fin.zero_eta] at hn ho
    simp [lgsx, hn, ho]; ring
  · simp only [Fin.mk_one] at hn ho
    simp [lgsx, hn, ho]; ring

theorem lgs_value (M K : ℝ) (σ : Fin 2) :
    ∑ j, lgsx σ j * (labelGadget (Fin 2) 1 M K).val σ j = K / 2 + M := by
  rw [lgs_sum]
  fin_cases σ
  · simp only [Fin.zero_eta]
    rw [lgs_val_none, lgs_val_self, lgs_val_ne M K (by decide : (0 : Fin 2) ≠ 1)]
    simp [lgsx]; ring
  · simp only [Fin.mk_one]
    rw [lgs_val_none, lgs_val_self, lgs_val_ne M K (by decide : (1 : Fin 2) ≠ 0)]
    simp [lgsx]; ring

theorem lgs_eq (β M K t : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hM : 1 ≤ M) (hK : 0 < K)
    (ht1 : 1 ≤ t) (htM : t ≤ M) (hkey : (1 - β) * (t * (K / 2 + 1)) = K / 2 + M) :
    (labelGadget (Fin 2) 1 M K).IsApproxEquilibrium β (fun _ => t) lgsx := by
  have ht0 : 0 ≤ t := by linarith
  have hlg : (labelGadget (Fin 2) 1 M K).M = M := rfl
  refine ⟨fun _ => ⟨ht1, by rw [hlg]; exact htM⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    cases j with
    | none => simp [lgsx]; norm_num
    | some σ' => by_cases h : i = σ' <;> simp [lgsx, h]
  · intro i j hx i'
    rw [lgs_bid, lgs_bid]
    cases j with
    | none =>
      rw [lgs_val_none, lgs_val_none]
      nlinarith [mul_nonneg hβ0 (mul_nonneg ht0 hK.le)]
    | some σ' =>
      by_cases h : i = σ'
      · subst h
        rw [lgs_val_self]
        by_cases h' : i' = i
        · subst h'; rw [lgs_val_self]
          nlinarith [mul_nonneg hβ0 (mul_nonneg ht0 (by linarith : (0:ℝ) ≤ M))]
        · rw [lgs_val_ne M K h']
          nlinarith [mul_nonneg hβ0 ht0, mul_le_mul_of_nonneg_left hM ht0]
      · simp [lgsx, h] at hx
  · intro j
    cases j with
    | none => simp [lgsx, Fin.sum_univ_two]; all_goals norm_num
    | some σ' => fin_cases σ' <;> simp [lgsx, Fin.sum_univ_two]
  · intro i
    rw [lgs_pay M K t hK ht0 i, lgs_value M K i, hkey]
  · intro i _
    rw [lgs_pay M K t hK ht0 i, lgs_value M K i, ← hkey]
    have hp : 0 ≤ t * (K / 2 + 1) := by positivity
    nlinarith

theorem solution (β M K : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hM : 1 ≤ M)
    (hK : 0 < K) (hKM : K / 2 + M ≤ (1 - β) * M * (K / 2 + 1)) :
    (∃ x : Fin 2 → Option (Fin 2) → ℝ, (labelGadget (Fin 2) 1 M K).IsApproxEquilibrium β
        (fun _ => (K / 2 + M) / ((1 - β) * (K / 2 + 1))) x) ∧
      1 / (1 - β) ≤ (K / 2 + M) / ((1 - β) * (K / 2 + 1)) := by
  have hb : 0 < 1 - β := by linarith
  have hd : 0 < (1 - β) * (K / 2 + 1) := by positivity
  have hge : 1 / (1 - β) ≤ (K / 2 + M) / ((1 - β) * (K / 2 + 1)) := by
    rw [div_le_div_iff₀ hb hd]; nlinarith
  refine ⟨⟨lgsx, lgs_eq β M K _ hβ0 hβ1 hM hK ?_ ?_ ?_⟩, hge⟩
  · have : 1 ≤ 1 / (1 - β) := by rw [le_div_iff₀ hb]; linarith
    linarith
  · rw [div_le_iff₀ hd]; linarith
  · field_simp

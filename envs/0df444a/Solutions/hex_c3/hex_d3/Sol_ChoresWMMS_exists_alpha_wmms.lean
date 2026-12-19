-- Prove2me | solution 1 for ChoresWMMS.exists_alpha_wmms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:48:34.269492+00:00
-- url     : https://prove2.me/submissions/6064676a-731f-42c9-96ee-a81cfab6eba9

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model
import Theorems.hex_c7.hex_ea.Thm_ShmoysTardos_lp_rounding
import Theorems.hex_8c.hex_d9.Thm_ChoresWMMS_fractional_assignment_duality
import Theorems.hex_f5.hex_e8.Thm_ChoresWMMS_multiscale_dual_bound

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS.Alpha

open Finset

variable {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]

theorem exists_opt (I : Instance N M) (i : N) :
    ∃ B : M → N, WMMS I i = I.w i * unfairness I i B := by
  obtain ⟨B, _, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → N))
    (fun A => unfairness I i A)
  exact ⟨B, by unfold WMMS; rw [hB]⟩

theorem cost_bundle_eq (I : Instance N M) (i : N) (A : M → N) (j : N) :
    I.cost i (bundle A j) = ∑ h ∈ univ.filter (fun h => A h = j), I.v i h := rfl

theorem wmms_nonneg (I : Instance N M) (hI : I.Valid) (i : N) : 0 ≤ WMMS I i := by
  obtain ⟨B, hB⟩ := exists_opt I i
  rw [hB]
  apply mul_nonneg (hI.1 i).le
  obtain ⟨j⟩ := ‹Nonempty N›
  exact le_trans (div_nonneg (Finset.sum_nonneg (fun e _ => hI.2 i e)) (hI.1 j).le)
    (Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (Finset.mem_univ j))

theorem exists_alpha_wmms (ρ r : ℝ) (hρ : 1 < ρ) (hρr : ρ < r) (I : Instance N M)
    (hI : I.Valid) :
    ∃ A : M → N, IsApproxWMMS I (ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) A := by
  classical
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by linarith
  have hκ : 0 < (1 + Real.log ρ) / ρ - 1 / r := by
    have h1 : 1 / r < 1 / ρ := one_div_lt_one_div_of_lt hρ0 hρr
    have h2 : 1 / ρ ≤ (1 + Real.log ρ) / ρ :=
      div_le_div_of_nonneg_right (by linarith [Real.log_pos hρ]) hρ0.le
    linarith
  set β := (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) with hβ
  have hβ0 : 0 ≤ β := div_nonneg (by
    have : 0 ≤ Real.log (r / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ0]; linarith)
    linarith) hκ.le
  by_cases hzero : ∃ i0, ∀ e, I.v i0 e = 0
  · obtain ⟨i0, hi0⟩ := hzero
    refine ⟨fun _ => i0, fun i => ?_⟩
    have : I.cost i (bundle (fun _ => i0) i) = 0 := by
      unfold Instance.cost bundle
      by_cases hi : i0 = i
      · subst hi; simp [hi0]
      · simp [hi]
    rw [this]
    exact mul_nonneg (by linarith) (wmms_nonneg I hI i)
  push Not at hzero
  have hw := hI.1
  -- every agent has a positive WMMS
  have hpos : ∀ i, 0 < WMMS I i := by
    intro i
    obtain ⟨e, he⟩ := hzero i
    have he' : 0 < I.v i e := lt_of_le_of_ne (hI.2 i e) (Ne.symm he)
    obtain ⟨B, hB⟩ := exists_opt I i
    rw [hB]
    apply mul_pos (hw i)
    have h1 : I.v i e ≤ I.cost i (bundle B (B e)) := by
      unfold Instance.cost bundle
      exact single_le_sum (f := fun e => I.v i e) (fun e _ => hI.2 i e) (by simp)
    have h2 := Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (Finset.mem_univ (B e))
    have h3 : 0 < I.cost i (bundle B (B e)) / I.w (B e) := div_pos (by linarith) (hw _)
    exact lt_of_lt_of_le h3 h2
  -- normalized costs
  set c : N → M → ℝ := fun i h => I.w i * I.v i h / WMMS I i with hcdef
  have hc : ∀ i h, 0 ≤ c i h := fun i h =>
    div_nonneg (mul_nonneg (hw i).le (hI.2 i h)) (hpos i).le
  have hpack : ∀ i, ∃ B : M → N, ∀ j, ∑ h ∈ univ.filter (fun h => B h = j), c i h ≤ I.w j := by
    intro i
    obtain ⟨B, hB⟩ := exists_opt I i
    refine ⟨B, fun j => ?_⟩
    have hunf : I.cost i (bundle B j) / I.w j ≤ unfairness I i B :=
      Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (Finset.mem_univ j)
    have hu : unfairness I i B = WMMS I i / I.w i := by
      rw [hB]; field_simp [(hw i).ne']
    rw [hu, div_le_div_iff₀ (hw j) (hw i)] at hunf
    have : ∑ h ∈ univ.filter (fun h => B h = j), c i h =
        I.w i * I.cost i (bundle B j) / WMMS I i := by
      simp only [c, cost_bundle_eq, mul_sum, sum_div]
    rw [this, div_le_iff₀ (hpos i)]
    linarith
  -- eligibility and the dual inequality
  set elig : N → M → Prop := fun i h => c i h ≤ ρ * I.w i
  obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := N)) I.w
  have hel : ∀ h, ∃ i, elig i h := by
    intro h
    refine ⟨imax, ?_⟩
    obtain ⟨B, hB⟩ := hpack imax
    have h1 : c imax h ≤ ∑ h' ∈ univ.filter (fun h' => B h' = B h), c imax h' :=
      single_le_sum (f := fun h => c imax h) (fun h _ => hc imax h) (by simp)
    have h2 : I.w (B h) ≤ I.w imax := by
      rw [← himax]; exact Finset.le_sup' I.w (Finset.mem_univ _)
    show c imax h ≤ ρ * I.w imax
    nlinarith [hB (B h), hw imax]
  have hdual : ∀ lam : N → ℝ, (∀ i, 0 ≤ lam i) → ∀ p : M → ℝ, (∀ h, 0 ≤ p h) →
      (∀ i h, elig i h → p h ≤ lam i * c i h) → ∑ h, p h ≤ β * ∑ i, lam i * I.w i := by
    intro lam hlam p hp hd
    have hm := multiscale_dual_bound I.w hw c hc hpack ρ r hρ hρr lam hlam p hp hd
    rw [hβ, div_mul_eq_mul_div, le_div_iff₀ hκ]
    linarith
  obtain ⟨x, hx0, hxel, hx1, hxload⟩ := fractional_assignment_duality I.w c elig hel β hdual hc
  -- rounding
  set m := Fintype.card N
  set n := Fintype.card M
  set eN := Fintype.equivFin N
  set eM := Fintype.equivFin M
  set p' : Fin m → Fin n → ℝ := fun i j => c (eN.symm i) (eM.symm j) / I.w (eN.symm i)
  set y : Fin m → Fin n → ℝ := fun i j => x (eN.symm i) (eM.symm j)
  have hp' : ∀ i j, 0 ≤ p' i j := fun i j => div_nonneg (hc _ _) (hw _).le
  have hy0 : ∀ i j, 0 ≤ y i j := fun i j => hx0 _ _
  have hy1 : ∀ j, ∑ i, y i j = 1 := by
    intro j
    rw [show (∑ i, y i j) = ∑ i : N, x i (eM.symm j) from
      Equiv.sum_comp eN.symm (fun i => x i (eM.symm j))]
    exact hx1 _
  have hload : ∀ i, ∑ j, p' i j * y i j ≤ β := by
    intro i
    have h1 : ∑ j, p' i j * y i j = (∑ h, c (eN.symm i) h * x (eN.symm i) h) / I.w (eN.symm i) := by
      rw [sum_div]
      exact Equiv.sum_comp eM.symm (fun h => c (eN.symm i) h / I.w (eN.symm i) * x (eN.symm i) h)
        |>.trans (by apply sum_congr rfl; intro h _; ring)
    rw [h1, div_le_iff₀ (hw _)]
    exact hxload _
  have hpmax : ∀ i j, 0 < y i j → p' i j ≤ ρ := by
    intro i j hyij
    have hel' : elig (eN.symm i) (eM.symm j) := by
      by_contra hne
      have := hxel _ _ hne
      simp only [y] at hyij
      linarith
    simp only [p']
    rw [div_le_iff₀ (hw _)]
    exact hel'
  obtain ⟨σ, -, -, hσ⟩ := ShmoysTardos.lp_rounding p' (fun _ _ => 0) β ρ hp' y hy0 hy1 hload
    hρ0.le hpmax
  refine ⟨fun h => eN.symm (σ (eM h)), fun i => ?_⟩
  have hb := hσ (eN i)
  have hsum : ∑ j ∈ univ.filter (fun j => σ j = eN i), p' (eN i) j =
      (∑ h ∈ univ.filter (fun h => eN.symm (σ (eM h)) = i), I.v i h) / WMMS I i := by
    rw [sum_filter, sum_filter, sum_div]
    rw [← Equiv.sum_comp eM]
    apply sum_congr rfl
    intro h _
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, p', c]
    have : (σ (eM h) = eN i) ↔ (eN.symm (σ (eM h)) = i) := by
      constructor
      · intro hh; rw [hh]; simp
      · intro hh; rw [← hh]; simp
    by_cases hh : σ (eM h) = eN i
    · rw [if_pos hh, if_pos (this.mp hh)]
      field_simp [(hw i).ne']
    · rw [if_neg hh, if_neg (fun h' => hh (this.mpr h'))]
      simp
  rw [hsum, div_le_iff₀ (hpos i)] at hb
  show I.cost i (bundle (fun h => eN.symm (σ (eM h))) i) ≤ (ρ + β) * WMMS I i
  rw [cost_bundle_eq]
  linarith

end ChoresWMMS.Alpha

open ChoresWMMS

theorem solution (ρ r : ℝ) (hρ : 1 < ρ) (hρr : ρ < r) {N M : Type} [Fintype N] [DecidableEq N]
    [Nonempty N] [Fintype M] [DecidableEq M] (I : ChoresWMMS.Instance N M) (hI : I.Valid) :
    ∃ A : M → N, IsApproxWMMS I (ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) A :=
  Alpha.exists_alpha_wmms ρ r hρ hρr I hI

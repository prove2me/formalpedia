-- Prove2me | solution 1 for AutobidInapprox.edge_price_low_approx_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:40:18.083719+00:00
-- url     : https://prove2.me/submissions/5eac9979-7fe9-493c-adaf-b5cff7be2382

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

open AutobidInapprox

theorem ils_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c := by
  classical
  exact (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem ils_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j := by
  classical
  exact (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

noncomputable def ilsV (ε M : ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![1 + ε, (1 + ε) / M], ![0, 1], ![1 / M, 0]]

noncomputable def ilsI (ε M : ℝ) : Instance (Fin 3) (Fin 2) :=
  ⟨ilsV ε M, M, fun _ => 0, fun _ _ => 0⟩

/-- multipliers with `p = 1/(1 − β)`: `m_E = M p/(1 + ε)`, `m_I = p²`, `m_c = 1 + ε`. -/
noncomputable def ilsm (ε M p : ℝ) : Fin 3 → ℝ := ![M * p / (1 + ε), p ^ 2, 1 + ε]

noncomputable def ilsx (X : ℝ) : Fin 3 → Fin 2 → ℝ := ![![1, X], ![0, 1 - X], ![0, 0]]

theorem ils_bid (ε M p : ℝ) (i : Fin 3) (j : Fin 2) :
    (ilsI ε M).bid (ilsm ε M p) i j = ilsm ε M p i * ilsV ε M i j := rfl

section
variable (ε M p : ℝ) (hε : 0 < ε) (hM : 0 < M)
include hε hM

theorem ils_b00 : (ilsI ε M).bid (ilsm ε M p) 0 0 = M * p := by
  have : (1 + ε) ≠ 0 := by linarith
  rw [ils_bid]; simp [ilsm, ilsV]; field_simp
theorem ils_b01 : (ilsI ε M).bid (ilsm ε M p) 0 1 = p := by
  have : (1 + ε) ≠ 0 := by linarith
  have : M ≠ 0 := hM.ne'
  rw [ils_bid]; simp [ilsm, ilsV]; field_simp
theorem ils_b10 : (ilsI ε M).bid (ilsm ε M p) 1 0 = 0 := by
  rw [ils_bid]; simp [ilsm, ilsV]
theorem ils_b11 : (ilsI ε M).bid (ilsm ε M p) 1 1 = p ^ 2 := by
  rw [ils_bid]; simp [ilsm, ilsV]
theorem ils_b20 : (ilsI ε M).bid (ilsm ε M p) 2 0 = (1 + ε) / M := by
  rw [ils_bid]; simp [ilsm, ilsV]; ring
theorem ils_b21 : (ilsI ε M).bid (ilsm ε M p) 2 1 = 0 := by
  rw [ils_bid]; simp [ilsm, ilsV]
end

section
variable (ε β M p : ℝ) (hε : 0 < ε) (hMpos : 0 < M) (hp0 : 0 ≤ p)
include hε hMpos hp0

theorem ils_h00 : (ilsI ε M).highestOther (ilsm ε M p) 0 0 = (1 + ε) / M := by
  have hq : 0 ≤ (1 + ε) / M := by positivity
  have b10 := ils_b10 ε M p hε hMpos
  have b20 := ils_b20 ε M p hε hMpos
  apply le_antisymm
  · apply ils_ho_le _ _ 0 0 hq
    intro i' hi'
    fin_cases i'
    · exact absurd rfl hi'
    · exact b10 ▸ hq
    · exact b20.le
  · have := ils_bid_le_ho (ilsI ε M) (ilsm ε M p) (i := (0 : Fin 3)) (i' := 2) (by decide) 0
    rwa [b20] at this

theorem ils_h01 : (ilsI ε M).highestOther (ilsm ε M p) 0 1 = p ^ 2 := by
  have b11 := ils_b11 ε M p hε hMpos
  have b21 := ils_b21 ε M p hε hMpos
  have hq : (0:ℝ) ≤ p ^ 2 := by positivity
  apply le_antisymm
  · apply ils_ho_le _ _ 0 1 hq
    intro i' hi'
    fin_cases i'
    · exact absurd rfl hi'
    · exact b11.le
    · exact b21 ▸ hq
  · have := ils_bid_le_ho (ilsI ε M) (ilsm ε M p) (i := (0 : Fin 3)) (i' := 1) (by decide) 1
    rwa [b11] at this

theorem ils_h11 : (ilsI ε M).highestOther (ilsm ε M p) 1 1 = p := by
  have b01 := ils_b01 ε M p hε hMpos
  have b21 := ils_b21 ε M p hε hMpos
  apply le_antisymm
  · apply ils_ho_le _ _ 1 1 hp0
    intro i' hi'
    fin_cases i'
    · exact b01.le
    · exact absurd rfl hi'
    · exact b21 ▸ hp0
  · have := ils_bid_le_ho (ilsI ε M) (ilsm ε M p) (i := (1 : Fin 3)) (i' := 0) (by decide) 1
    rwa [b01] at this

theorem ils_top (hβ0 : 0 ≤ β) (hp1 : (1 - β) * p = 1) (hpge : 1 ≤ p) (hMp : 1 ≤ M * p)
    (hq1 : (1 + ε) / M ≤ 1) (X : ℝ) :
    ∀ i j, 0 < ilsx X i j → ∀ i', (1 - β) * (ilsI ε M).bid (ilsm ε M p) i' j ≤
      (ilsI ε M).bid (ilsm ε M p) i j := by
  have b00 := ils_b00 ε M p hε hMpos
  have b01 := ils_b01 ε M p hε hMpos
  have b10 := ils_b10 ε M p hε hMpos
  have b11 := ils_b11 ε M p hε hMpos
  have b20 := ils_b20 ε M p hε hMpos
  have b21 := ils_b21 ε M p hε hMpos
  have hq0 : 0 ≤ (1 + ε) / M := by positivity
  have hMp0 : 0 ≤ M * p := by linarith only [hMp]
  have top0 : ∀ i', (1 - β) * (ilsI ε M).bid (ilsm ε M p) i' 0 ≤
      (ilsI ε M).bid (ilsm ε M p) 0 0 := by
    have t0 : (1 - β) * (ilsI ε M).bid (ilsm ε M p) 0 0 ≤ (ilsI ε M).bid (ilsm ε M p) 0 0 := by
      rw [b00]; nlinarith only [mul_nonneg hβ0 hMp0]
    have t1 : (1 - β) * (ilsI ε M).bid (ilsm ε M p) 1 0 ≤ (ilsI ε M).bid (ilsm ε M p) 0 0 := by
      rw [b00, b10]; linarith only [hMp]
    have t2 : (1 - β) * (ilsI ε M).bid (ilsm ε M p) 2 0 ≤ (ilsI ε M).bid (ilsm ε M p) 0 0 := by
      rw [b00, b20]; nlinarith only [mul_nonneg hβ0 hq0, hq1, hMp]
    intro i'; fin_cases i'
    exacts [t0, t1, t2]
  have topE1 : ∀ i', (1 - β) * (ilsI ε M).bid (ilsm ε M p) i' 1 ≤
      (ilsI ε M).bid (ilsm ε M p) 0 1 := by
    have t0 : (1 - β) * (ilsI ε M).bid (ilsm ε M p) 0 1 ≤ (ilsI ε M).bid (ilsm ε M p) 0 1 := by
      rw [b01]; nlinarith only [mul_nonneg hβ0 hp0]
    have t1 : (1 - β) * (ilsI ε M).bid (ilsm ε M p) 1 1 ≤ (ilsI ε M).bid (ilsm ε M p) 0 1 := by
      rw [b01, b11]
      have : (1 - β) * p ^ 2 = p := by rw [sq, ← mul_assoc, hp1, one_mul]
      linarith only [this]
    have t2 : (1 - β) * (ilsI ε M).bid (ilsm ε M p) 2 1 ≤ (ilsI ε M).bid (ilsm ε M p) 0 1 := by
      rw [b01, b21]; linarith only [hp0]
    intro i'; fin_cases i'
    exacts [t0, t1, t2]
  have topI1 : ∀ i', (1 - β) * (ilsI ε M).bid (ilsm ε M p) i' 1 ≤
      (ilsI ε M).bid (ilsm ε M p) 1 1 := by
    have t0 : (1 - β) * (ilsI ε M).bid (ilsm ε M p) 0 1 ≤ (ilsI ε M).bid (ilsm ε M p) 1 1 := by
      rw [b01, b11]; nlinarith only [hp1, hpge]
    have t1 : (1 - β) * (ilsI ε M).bid (ilsm ε M p) 1 1 ≤ (ilsI ε M).bid (ilsm ε M p) 1 1 := by
      rw [b11]; nlinarith only [mul_nonneg hβ0 (sq_nonneg p)]
    have t2 : (1 - β) * (ilsI ε M).bid (ilsm ε M p) 2 1 ≤ (ilsI ε M).bid (ilsm ε M p) 1 1 := by
      rw [b11, b21]; nlinarith only [sq_nonneg p]
    intro i'; fin_cases i'
    exacts [t0, t1, t2]
  intro i j hx i'
  fin_cases i <;> fin_cases j <;> simp [ilsx] at hx
  · exact top0 i'
  · exact topE1 i'
  · exact topI1 i'
end

theorem ils_eq (ε β M X : ℝ) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : β * (1 + ε) ≤ ε)
    (hM : 1 + ε < M) (hM2 : 1 / (1 - β) ^ 2 ≤ M) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hkey : 1 + ε + X * ((1 + ε) / M) =
      (1 + β) * ((1 + ε) / M + X * (1 / (1 - β)) ^ 2)) :
    (ilsI ε M).IsApproxEquilibrium β (ilsm ε M (1 / (1 - β))) (ilsx X) := by
  set p := 1 / (1 - β) with hp
  have hβ1 : β < 1 := by nlinarith only [hβ, hε, hβ0]
  have hb : 0 < 1 - β := by linarith only [hβ1]
  have hp1 : (1 - β) * p = 1 := by rw [hp]; field_simp
  have hpge : 1 ≤ p := by rw [hp, le_div_iff₀ hb]; linarith only [hβ0]
  have hp0 : 0 ≤ p := by linarith only [hpge]
  have hp2 : p ^ 2 = 1 / (1 - β) ^ 2 := by rw [hp]; field_simp
  have hMpos : 0 < M := by linarith only [hM, hε]
  have hq : 0 ≤ (1 + ε) / M := by positivity
  have hq1 : (1 + ε) / M ≤ 1 := by rw [div_le_one hMpos]; linarith only [hM]
  have hMp : 1 ≤ M * p := by nlinarith only [hM, hpge, hε]
  have h00 := ils_h00 ε M p hε hMpos hp0
  have h01 := ils_h01 ε M p hε hMpos hp0
  have h11 := ils_h11 ε M p hε hMpos hp0
  have hpe : p ≤ 1 + ε := by
    rw [hp, div_le_iff₀ hb]; nlinarith only [hβ, hβ0, hε]
  have hmE1 : 1 ≤ M * p / (1 + ε) := by
    rw [le_div_iff₀ (by linarith only [hε])]; nlinarith only [hM, hpge, hε]
  have hmEM : M * p / (1 + ε) ≤ M := by
    rw [div_le_iff₀ (by linarith only [hε])]; nlinarith only [hpe, hMpos]
  have hp2M : p ^ 2 ≤ M := by rw [hp2]; exact hM2
  have hp21 : 1 ≤ p ^ 2 := by nlinarith only [hpge]
  refine ⟨?_, ?_, ils_top ε β M p hε hMpos hp0 hβ0 hp1 hpge hMp hq1 X, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hmE1, hmEM⟩
    · exact ⟨hp21, hp2M⟩
    · exact ⟨by simp [ilsm]; linarith only [hε], by simp [ilsm, ilsI]; linarith only [hM]⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ilsx] <;> (try constructor) <;>
      linarith only [hX0, hX1]
  · intro j
    fin_cases j <;> simp [ilsx, Fin.sum_univ_three]
  · intro i
    fin_cases i
    · show (1 - β) * ∑ j, ilsx X 0 j * (ilsI ε M).highestOther (ilsm ε M p) 0 j ≤
        ∑ j, ilsx X 0 j * (ilsI ε M).val 0 j
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h00, h01]
      simp [ilsx, ilsI, ilsV]
      have hP : 0 ≤ (1 + ε) / M + X * p ^ 2 := by positivity
      nlinarith only [hkey, mul_nonneg hβ0 hP]
    · show (1 - β) * ∑ j, ilsx X 1 j * (ilsI ε M).highestOther (ilsm ε M p) 1 j ≤
        ∑ j, ilsx X 1 j * (ilsI ε M).val 1 j
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h11]
      simp [ilsx, ilsI, ilsV]
      have : (1 - β) * ((1 - X) * p) = 1 - X := by
        rw [mul_comm (1 - X) p, ← mul_assoc, hp1, one_mul]
      linarith only [this]
    · simp [Fin.sum_univ_two, ilsx]
  · intro i hi
    fin_cases i
    · show ∑ j, ilsx X 0 j * (ilsI ε M).val 0 j ≤
        (1 + β) * ∑ j, ilsx X 0 j * (ilsI ε M).highestOther (ilsm ε M p) 0 j
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h00, h01]
      simp [ilsx, ilsI, ilsV]
      linarith only [hkey]
    · show ∑ j, ilsx X 1 j * (ilsI ε M).val 1 j ≤
        (1 + β) * ∑ j, ilsx X 1 j * (ilsI ε M).highestOther (ilsm ε M p) 1 j
      rw [Fin.sum_univ_two, Fin.sum_univ_two, h11]
      simp [ilsx, ilsI, ilsV]
      have h1X : 0 ≤ 1 - X := by linarith only [hX1]
      nlinarith only [mul_nonneg h1X (by linarith only [hpge] : (0:ℝ) ≤ p - 1),
        mul_nonneg (mul_nonneg h1X hβ0) hp0]
    · simp [Fin.sum_univ_two, ilsx]

theorem solution (ε β M : ℝ) (hε : 0 < ε) (hβ0 : 0 ≤ β)
    (hβ : β * (1 + ε) ≤ ε) (hM : 1 + ε < M) (hM2 : 1 / (1 - β) ^ 2 ≤ M)
    (hX : (1 + ε) * (1 - (1 + β) / M) ≤ (1 + β) / (1 - β) ^ 2 - (1 + ε) / M) :
    ∃ (I : Instance (Fin 3) (Fin 2)) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 2 → ℝ),
      I.M = M ∧ EdgeGadget I ε 0 1 (fun _ : Unit => (2 : Fin 3)) 0 1 ∧
      I.IsApproxEquilibrium β m x ∧ m 2 = 1 + ε ∧
      x 0 0 = 1 ∧ x 0 0 * I.highestOther m 0 0 = (1 + ε) / M := by
  have hβ1 : β < 1 := by nlinarith
  have hb : 0 < 1 - β := by linarith
  have hMpos : 0 < M := by linarith
  set D := (1 + β) / (1 - β) ^ 2 - (1 + ε) / M with hD
  have hD1 : 1 ≤ (1 + β) / (1 - β) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hq : (1 + ε) / M < 1 := by rw [div_lt_one hMpos]; linarith
  have hDpos : 0 < D := by rw [hD]; linarith
  set X := (1 + ε) * (1 - (1 + β) / M) / D with hXd
  have hXD : X * D = (1 + ε) * (1 - (1 + β) / M) := by rw [hXd]; field_simp
  have hn : 0 ≤ 1 - (1 + β) / M := by
    rw [sub_nonneg, div_le_one hMpos]; nlinarith
  have hX0 : 0 ≤ X := by rw [hXd]; positivity
  have hX1 : X ≤ 1 := by rw [hXd, div_le_one hDpos]; exact hX
  have hkey : 1 + ε + X * ((1 + ε) / M) =
      (1 + β) * ((1 + ε) / M + X * (1 / (1 - β)) ^ 2) := by
    have e1 : (1 / (1 - β)) ^ 2 * (1 + β) = (1 + β) / (1 - β) ^ 2 := by
      field_simp
    have e2 : (1 + β) / M * (1 + ε) = (1 + ε) * ((1 + β) / M) := by ring
    have e3 : (1 + β) * ((1 + ε) / M) = (1 + ε) * ((1 + β) / M) := by ring
    rw [hD] at hXD
    nlinarith [e1, e3]
  refine ⟨ilsI ε M, ilsm ε M (1 / (1 - β)), ilsx X, rfl, ?_,
    ils_eq ε β M X hε hβ0 hβ hM hM2 hX0 hX1 hkey, by simp [ilsm], by simp [ilsx], ?_⟩
  refine
    { c_inj := fun a b _ => Subsingleton.elim a b
      edge_ne_inc := by decide
      edge_ne_c := fun _ => by decide
      inc_ne_c := fun _ => by decide
      items_ne := by decide
      val_edge_edge := by simp [ilsI, ilsV]
      val_c_edge := fun _ => by simp [ilsI, ilsV]
      val_other_edge := ?_
      val_edge_inc := by simp [ilsI, ilsV]
      val_inc_inc := by simp [ilsI, ilsV]
      val_other_inc := ?_
      val_edge_rest := ?_
      val_inc_rest := ?_
      reserve_edge := rfl
      reserve_inc := rfl }
  · intro i h0 hc
    fin_cases i
    · exact absurd rfl h0
    · simp [ilsI, ilsV]
    · exact absurd rfl (hc ())
  · intro i h0 h1
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · simp [ilsI, ilsV]
  · intro j h0 h1
    fin_cases j
    · exact absurd rfl h0
    · exact absurd rfl h1
  · intro j h1
    fin_cases j
    · simp [ilsI, ilsV]
    · exact absurd rfl h1
  rw [ils_h00 ε M (1 / (1 - β)) hε hMpos (by positivity)]
  simp [ilsx]

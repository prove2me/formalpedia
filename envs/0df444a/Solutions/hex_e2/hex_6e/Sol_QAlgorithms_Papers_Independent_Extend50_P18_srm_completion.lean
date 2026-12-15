-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P18.srm_completion
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:53:04.255364+00:00
-- url     : https://prove2.me/submissions/0044316b-c6c8-4f95-aaba-6ca9598d9440

import Definitions.hex_ce.hex_dd.Def_QAlgorithms_Papers_Independent_Extend50_P18

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder

open QAlgorithms.Papers.Independent.Extend50.P18

attribute [local instance] Classical.propDecidable

namespace SrmAux

lemma signal_psd {d N k : ℕ} (hd : 0 < d) (i : PortChoice N k) :
    (mpbtSignal (d := d) i).PosSemidef := by
  let z0 : Fin d := ⟨0, hd⟩
  let key : ProtocolIndex d N k → (Fin N → Fin d) := fun x a =>
    if ∃ l : Fin k, i l = a then z0 else x.1 a
  let P : ProtocolIndex d N k → Prop := fun x => ∀ l : Fin k, x.1 (i l) = x.2 l
  let B : Matrix (Fin N → Fin d) (ProtocolIndex d N k) ℂ :=
    Matrix.of fun z x => if P x ∧ key x = z then 1 else 0
  have hkey : ∀ x y : ProtocolIndex d N k,
      (∀ a : Fin N, (∀ l : Fin k, i l ≠ a) → x.1 a = y.1 a) ↔ key x = key y := by
    intro x y
    constructor
    · intro h; funext a
      by_cases ha : ∃ l : Fin k, i l = a
      · simp [key, ha]
      · simp only [key, ha, if_false]
        exact h a (fun l hl => ha ⟨l, hl⟩)
    · intro h a ha
      have := congrFun h a
      have hn : ¬ ∃ l : Fin k, i l = a := fun ⟨l, hl⟩ => ha l hl
      simpa [key, hn] using this
  have hM : mpbtSignal (d := d) i = ((d : ℂ) ^ N)⁻¹ • (Bᴴ * B) := by
    ext x y
    simp only [mpbtSignal, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, B, smul_eq_mul]
    rw [show (∑ z, star (if P x ∧ key x = z then (1:ℂ) else 0) *
        (if P y ∧ key y = z then 1 else 0)) =
        if P x ∧ P y ∧ key x = key y then 1 else 0 by
      by_cases hx : P x
      · simp only [hx, true_and]
        rw [Finset.sum_eq_single (key x)]
        · by_cases hy : P y <;> by_cases hk : key y = key x
          · simp [hy, hk]
          · simp [hy, hk, Ne.symm hk]
          · simp [hy, hk]
          · simp [hy, hk]
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      · simp [hx]]
    simp only [hkey x y]
    by_cases h : (key x = key y ∧ P x ∧ P y)
    · obtain ⟨h1, h2, h3⟩ := h
      simp only [P] at h2 h3
      simp [h1, h2, h3, P]
    · have : ¬ (P x ∧ P y ∧ key x = key y) := fun ⟨a, b, c⟩ => h ⟨c, a, b⟩
      rw [if_neg this, if_neg]; · simp
      rintro ⟨a, b, c⟩; exact h ⟨a, b, c⟩
  rw [hM]
  have hpos : (0:ℝ) ≤ ((d:ℝ) ^ N)⁻¹ := by positivity
  have : ((d : ℂ) ^ N)⁻¹ = (((d:ℝ) ^ N)⁻¹ : ℝ) := by push_cast; rfl
  rw [this]
  exact (Matrix.posSemidef_conjTranspose_mul_self B).smul (by exact_mod_cast hpos)

end SrmAux

open SrmAux in
theorem solution (d N k : ℕ) (hd : 0 < d) (hk : 0 < k) (hports : 2*k ≤ N) :
    (∀ i : PortChoice N k, (srmEffect (d := d) i).PosSemidef) ∧
    (∑ i : PortChoice N k, srmEffect (d := d) i) = 1 ∧
    protocolFidelity (d := d) (N := N) (k := k) srmEffect =
      protocolFidelity (d := d) (N := N) (k := k) srmRaw := by
  set M := mpbtOperator d N k with hMdef
  have hMpsd : M.PosSemidef := by
    rw [hMdef, mpbtOperator]
    exact Matrix.posSemidef_sum _ (fun i _ => signal_psd hd i)
  have hMsa : IsSelfAdjoint M := hMpsd.1
  set R := inverseRoot d N k with hRdef
  let f : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹
  let g : ℝ → ℝ := fun t => if 0 < t then 1 else 0
  have hfin := (Matrix.finite_real_spectrum (A := M))
  have hRsa : Rᴴ = R := by
    have : IsSelfAdjoint R := by rw [hRdef, inverseRoot]; exact cfc_predicate _ _
    exact this
  have hRMR : R * M * R = cfc g M := by
    rw [hRdef, inverseRoot]
    conv_lhs => rw [show M = cfc (fun t : ℝ => t) M from (cfc_id' ℝ M).symm]
    rw [← cfc_mul (hf := hfin.continuousOn _) (hg := hfin.continuousOn _),
      ← cfc_mul (hf := hfin.continuousOn _) (hg := hfin.continuousOn _)]
    apply cfc_congr
    intro t _
    simp only [g]
    split_ifs with ht
    · have hs : Real.sqrt t ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt ht.le]
    · have : Real.sqrt t = 0 := Real.sqrt_eq_zero'.mpr (not_lt.mp ht)
      simp [this]
  have hsumRaw : (∑ i : PortChoice N k, srmRaw (d := d) i) = R * M * R := by
    simp only [srmRaw, hMdef, hRdef, mpbtOperator, Finset.mul_sum, Finset.sum_mul]
  have hOneSub : 1 - R * M * R = cfc (fun t => 1 - g t) M := by
    rw [hRMR, cfc_sub (hf := hfin.continuousOn _) (hg := hfin.continuousOn _), cfc_const_one ℝ M]
  have hOneSubPsd : (1 - R * M * R).PosSemidef := by
    rw [hOneSub, ← Matrix.nonneg_iff_posSemidef]
    apply cfc_nonneg
    intro t _
    simp only [g]; split_ifs <;> norm_num
  have hOneSubM : (1 - R * M * R) * M = 0 := by
    rw [hOneSub]
    calc cfc (fun t => 1 - g t) M * M = cfc (fun t => 1 - g t) M * cfc (fun t : ℝ => t) M := by
          rw [cfc_id' ℝ M]
      _ = cfc (fun t => (1 - g t) * t) M := by
          rw [← cfc_mul (hf := hfin.continuousOn _) (hg := hfin.continuousOn _)]
      _ = cfc (fun _ : ℝ => (0:ℝ)) M := by
          apply cfc_congr
          intro t ht
          have h0 : 0 ≤ t := spectrum_nonneg_of_nonneg hMpsd.nonneg ht
          simp only [g]
          split_ifs with h
          · ring
          · have : t = 0 := le_antisymm (not_lt.mp h) h0
            simp [this]
      _ = 0 := cfc_zero ℝ M
  have hcard : (Fintype.card (PortChoice N k) : ℂ) ≠ 0 := by
    have : Nonempty (PortChoice N k) := ⟨Fin.castLEEmb (by omega)⟩
    exact_mod_cast (Fintype.card_pos (α := PortChoice N k)).ne'
  have hrem : srmRemainder d N k = ((Fintype.card (PortChoice N k) : ℂ)⁻¹) • (1 - R * M * R) := by
    rw [srmRemainder, hsumRaw]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [srmEffect]
    refine Matrix.PosSemidef.add ?_ ?_
    · rw [srmRaw, ← hRdef]
      have := (signal_psd hd i).conjTranspose_mul_mul_same R
      rwa [hRsa] at this
    · rw [hrem]
      have hc : (0:ℝ) ≤ ((Fintype.card (PortChoice N k) : ℝ)⁻¹) := by positivity
      have : ((Fintype.card (PortChoice N k) : ℂ)⁻¹) = (((Fintype.card (PortChoice N k) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this]
      exact hOneSubPsd.smul (by exact_mod_cast hc)
  · simp only [srmEffect, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
    rw [hrem, hsumRaw, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hcard, one_smul]
    abel
  · unfold protocolFidelity
    congr 1
    simp only [srmEffect, add_mul, Matrix.trace_add, Complex.add_re, Finset.sum_add_distrib]
    have : (∑ i : PortChoice N k, (srmRemainder d N k * mpbtSignal i).trace.re) = 0 := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, ← mpbtOperator, hrem,
        Matrix.smul_mul, hOneSubM]
      simp
    rw [this, add_zero]

-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.spectral_distinguishes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:56:04.273675+00:00
-- url     : https://prove2.me/submissions/df963dfd-f03c-4376-aa13-575506adb1a3

import Mathlib
import Definitions.hex_fd.hex_be.Def_WeightedSpectralSketch_LowerBound_Graph
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat
import Definitions.hex_ff.hex_ea.Def_WeightedSpectralSketch_LowerBound_Ring
import Definitions.hex_cf.hex_84.Def_WeightedSpectralSketch_LowerBound_Anchor
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
open MeasureTheory Matrix
open scoped ENNReal
namespace WeightedSpectralSketch.LowerBound.ANCAux
theorem sum_inv_sq_le (n : ℕ) :
    ∑ d ∈ Finset.range n, (1 : ℝ) / ((d : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have key : (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 2 / ((n : ℝ) + 1) - 2 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      have e : (2:ℝ) / ((n:ℝ) + 1) - 2 / ((n:ℝ) + 1 + 1) = 2 / (((n:ℝ) + 1) * ((n:ℝ) + 2)) := by
        field_simp; ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
theorem cycDist_add {ℓ : ℕ} [NeZero ℓ] (i d : Fin ℓ) :
    cycDist ℓ i ((i + d : Fin ℓ) : ℕ) = min (d : ℕ) (ℓ - d) := by
  have hi := i.isLt
  have hd := d.isLt
  rw [Fin.val_add]
  unfold cycDist Nat.dist
  by_cases h : (i : ℕ) + d < ℓ
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : ((i : ℕ) + d) % ℓ = (i : ℕ) + d - ℓ := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega
theorem row_sum_le {ℓ : ℕ} [NeZero ℓ] (i : Fin ℓ) :
    ∑ j : Fin ℓ, (if i = j then (0 : ℝ) else 1 / ((cycDist ℓ i j : ℕ) : ℝ) ^ 2) ≤ 4 := by
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  simp only [Equiv.coe_addLeft, cycDist_add]
  have hiff : ∀ d : Fin ℓ, (i = i + d) ↔ (d : ℕ) = 0 := by
    intro d; constructor
    · intro h; have := congrArg (fun x => x - i) h; simp at this; simp [← this]
    · intro h; have : d = 0 := Fin.ext (by simpa using h); simp [this]
  simp only [hiff]
  rw [Fin.sum_univ_eq_sum_range (fun d => if d = 0 then (0:ℝ) else 1 / ((min d (ℓ - d) : ℕ) : ℝ) ^ 2)]
  set h : ℕ → ℝ := fun d => if d = 0 then 0 else 1 / (d : ℝ) ^ 2 with hh
  have hb : ∀ d ∈ Finset.range ℓ, (if d = 0 then (0:ℝ) else 1 / ((min d (ℓ - d) : ℕ) : ℝ) ^ 2)
      ≤ h d + h (ℓ - d) := by
    intro d hd
    rw [Finset.mem_range] at hd
    by_cases h0 : d = 0
    · simp [h0, hh]; split_ifs <;> positivity
    · have h1 : ℓ - d ≠ 0 := by omega
      simp only [h0, if_false, hh, h1]
      rcases le_total d (ℓ - d) with hle | hle
      · rw [min_eq_left hle]; have : (0:ℝ) ≤ 1 / (((ℓ - d : ℕ) : ℝ)) ^ 2 := by positivity
        linarith
      · rw [min_eq_right hle]; have : (0:ℝ) ≤ 1 / ((d : ℕ) : ℝ) ^ 2 := by positivity
        linarith
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_add_distrib]
  have e2 : ∑ d ∈ Finset.range ℓ, h (ℓ - d) = ∑ d ∈ Finset.range ℓ, h (d + 1) := by
    rw [← Finset.sum_range_reflect (fun d => h (d + 1)) ℓ]
    apply Finset.sum_congr rfl; intro d hd; rw [Finset.mem_range] at hd
    congr 1; omega
  have e3 : ∑ d ∈ Finset.range ℓ, h (d + 1) ≤ 2 := by
    have := sum_inv_sq_le ℓ
    have hpos : (0:ℝ) ≤ 2 / ((ℓ : ℝ) + 1) := by positivity
    calc _ = ∑ d ∈ Finset.range ℓ, (1 : ℝ) / ((d : ℝ) + 1) ^ 2 := by
            apply Finset.sum_congr rfl; intro d _; simp [hh]
      _ ≤ 2 := by linarith
  have e1 : ∑ d ∈ Finset.range ℓ, h d ≤ ∑ d ∈ Finset.range ℓ, h (d + 1) := by
    obtain ⟨m, hm⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by have := NeZero.ne ℓ; omega⟩
    rw [hm, Finset.sum_range_succ', Finset.sum_range_succ]
    have : h 0 = 0 := by simp [hh]
    have : 0 ≤ h (m + 1) := by simp only [hh]; split_ifs <;> positivity
    linarith
  linarith
noncomputable def psiR (ℓ b : ℕ) (p : Fin ℓ × Fin b) : ℝ :=
  2 * ((min (p.1 : ℕ) (ℓ - p.1) : ℕ) : ℝ) / ℓ
theorem psi_diff_sq {ℓ b : ℕ} (p p' : Fin ℓ × Fin b) :
    (psiR ℓ b p - psiR ℓ b p') ^ 2 ≤ 4 * ((cycDist ℓ p.1 p'.1 : ℕ) : ℝ) ^ 2 / (ℓ : ℝ) ^ 2 := by
  have hp := p.1.isLt; have hp' := p'.1.isLt
  unfold psiR
  have hm : |(((min (p.1 : ℕ) (ℓ - p.1) : ℕ) : ℝ)) - ((min (p'.1 : ℕ) (ℓ - p'.1) : ℕ) : ℝ)| ≤
      ((cycDist ℓ p.1 p'.1 : ℕ) : ℝ) := by
    rw [abs_le]; unfold cycDist Nat.dist
    constructor
    · have : (min (p'.1 : ℕ) (ℓ - p'.1)) ≤ min (p.1 : ℕ) (ℓ - p.1) +
          min ((p.1 : ℕ) - p'.1 + (p'.1 - p.1)) (ℓ - ((p.1 : ℕ) - p'.1 + (p'.1 - p.1))) := by omega
      have := (Nat.cast_le (α := ℝ)).2 this; push_cast at this ⊢; linarith
    · have : (min (p.1 : ℕ) (ℓ - p.1)) ≤ min (p'.1 : ℕ) (ℓ - p'.1) +
          min ((p.1 : ℕ) - p'.1 + (p'.1 - p.1)) (ℓ - ((p.1 : ℕ) - p'.1 + (p'.1 - p.1))) := by omega
      have := (Nat.cast_le (α := ℝ)).2 this; push_cast at this ⊢; linarith
  rcases Nat.eq_zero_or_pos ℓ with h0 | hl
  · subst h0; simp
  have hl' : (0:ℝ) < ℓ := by exact_mod_cast hl
  have : (2 * ((min (p.1 : ℕ) (ℓ - p.1) : ℕ) : ℝ) / ℓ - 2 * ((min (p'.1 : ℕ) (ℓ - p'.1) : ℕ) : ℝ) / ℓ) =
      2 / ℓ * ((((min (p.1 : ℕ) (ℓ - p.1) : ℕ) : ℝ)) - ((min (p'.1 : ℕ) (ℓ - p'.1) : ℕ) : ℝ)) := by
    field_simp
  rw [this, mul_pow]
  have h2 : ((((min (p.1 : ℕ) (ℓ - p.1) : ℕ) : ℝ)) - ((min (p'.1 : ℕ) (ℓ - p'.1) : ℕ) : ℝ)) ^ 2 ≤
      ((cycDist ℓ p.1 p'.1 : ℕ) : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have : (2 / (ℓ:ℝ)) ^ 2 = 4 / (ℓ : ℝ) ^ 2 := by ring
  rw [this]
  calc 4 / (ℓ:ℝ) ^ 2 * _ ≤ 4 / (ℓ:ℝ) ^ 2 * ((cycDist ℓ p.1 p'.1 : ℕ) : ℝ) ^ 2 := by gcongr
    _ = _ := by ring
theorem ring_energy_le {ℓ b : ℕ} [NeZero ℓ] (wint : ℝ) :
    ∑ p : Fin ℓ × Fin b, ∑ p' : Fin ℓ × Fin b,
      slotWeight ℓ b wint p p' * (psiR ℓ b p - psiR ℓ b p') ^ 2 ≤ 1 := by
  have hl : (0:ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · subst hb0; simp
  have hb : (0:ℝ) < b := by exact_mod_cast hbpos
  set g : Fin ℓ → Fin ℓ → ℝ := fun i j =>
    if i = j then 0 else (1 / (4 * ℓ * (b:ℝ) ^ 2)) * (1 / ((cycDist ℓ i j : ℕ) : ℝ) ^ 2) with hg
  have hterm : ∀ p p' : Fin ℓ × Fin b,
      slotWeight ℓ b wint p p' * (psiR ℓ b p - psiR ℓ b p') ^ 2 ≤ g p.1 p'.1 := by
    intro p p'
    by_cases h : p.1 = p'.1
    · have : psiR ℓ b p = psiR ℓ b p' := by simp [psiR, h]
      simp [this, hg, h]
    · simp only [slotWeight, h, if_false, hg]
      have hL : 1 ≤ cycDist ℓ p.1 p'.1 := by
        have := p.1.isLt; have := p'.1.isLt
        have : (p.1 : ℕ) ≠ p'.1 := fun e => h (Fin.ext e)
        unfold cycDist Nat.dist; omega
      have hL' : (1:ℝ) ≤ ((cycDist ℓ p.1 p'.1 : ℕ) : ℝ) := by exact_mod_cast hL
      set L : ℝ := ((cycDist ℓ p.1 p'.1 : ℕ) : ℝ)
      have hd := psi_diff_sq p p'
      have hLp : 0 < L := by linarith
      calc (ℓ:ℝ) / (16 * (b:ℝ) ^ 2) / L ^ 4 * (psiR ℓ b p - psiR ℓ b p') ^ 2
          ≤ (ℓ:ℝ) / (16 * (b:ℝ) ^ 2) / L ^ 4 * (4 * L ^ 2 / (ℓ:ℝ) ^ 2) := by gcongr
        _ = 1 / (4 * ℓ * (b:ℝ) ^ 2) * (1 / L ^ 2) := by field_simp; ring
  calc _ ≤ ∑ p : Fin ℓ × Fin b, ∑ p' : Fin ℓ × Fin b, g p.1 p'.1 :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => hterm p p'
    _ = (b:ℝ) ^ 2 * ∑ i : Fin ℓ, ∑ j : Fin ℓ, g i j := by
        have hF : ∀ F : Fin ℓ → ℝ, ∑ p : Fin ℓ × Fin b, F p.1 = (b:ℝ) * ∑ i, F i := by
          intro F; simp [Fintype.sum_prod_type, Finset.sum_const, Finset.mul_sum]
        simp only [hF (fun j => _)]
        rw [hF (fun i => (b:ℝ) * ∑ j, g i j), ← Finset.mul_sum]; ring
    _ = (1 / (4 * ℓ)) * ∑ i : Fin ℓ, ∑ j : Fin ℓ,
          (if i = j then (0 : ℝ) else 1 / ((cycDist ℓ i j : ℕ) : ℝ) ^ 2) := by
        simp only [hg, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
        split_ifs
        · simp
        · field_simp
    _ ≤ (1 / (4 * ℓ)) * ∑ _i : Fin ℓ, (4 : ℝ) := by
        gcongr with i; exact row_sum_le i
    _ = 1 := by simp; field_simp
section lap
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem pairWeight_add (w₁ w₂ : EdgeSlot V → ℝ) (u v : V) :
    pairWeight (w₁ + w₂) u v = pairWeight w₁ u v + pairWeight w₂ u v := by
  unfold pairWeight; split_ifs <;> simp
theorem laplacianForm_add (w₁ w₂ : EdgeSlot V → ℝ) (x : V → ℝ) :
    laplacianForm (w₁ + w₂) x = laplacianForm w₁ x + laplacianForm w₂ x := by
  unfold laplacianForm SpectralSparsify.Sampling.lapForm
  simp only [pairWeight_add, add_mul, Finset.sum_add_distrib, mul_add]
theorem laplacianForm_nonneg (w : EdgeSlot V → ℝ) (hw : ∀ e, 0 ≤ w e) (x : V → ℝ) :
    0 ≤ laplacianForm w x := by
  unfold laplacianForm SpectralSparsify.Sampling.lapForm
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg; intro u _; apply Finset.sum_nonneg; intro v _
  apply mul_nonneg _ (sq_nonneg _)
  unfold pairWeight; split_ifs
  · exact le_rfl
  · exact hw _
theorem pairWeight_indicator {a c : V} (hac : a ≠ c) (u v : V) :
    pairWeight (fun e : EdgeSlot V => if e.1 = s(a, c) then (1:ℝ) else 0) u v =
      (if v = c ∧ u = a then 1 else 0) + (if v = a ∧ u = c then 1 else 0) := by
  unfold pairWeight
  by_cases huv : u = v
  · subst huv
    simp only [dite_true]
    have h1 : ¬ (u = c ∧ u = a) := fun h => hac (h.2.symm.trans h.1)
    have h2 : ¬ (u = a ∧ u = c) := fun h => hac (h.1.symm.trans h.2)
    simp [h1, h2]
  · simp only [huv, dite_false, Sym2.eq_iff]
    by_cases h1 : u = a ∧ v = c
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hac, hac.symm]
    · by_cases h2 : u = c ∧ v = a
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hac, hac.symm]
      · have h1' : ¬ (v = c ∧ u = a) := fun h => h1 ⟨h.2, h.1⟩
        have h2' : ¬ (v = a ∧ u = c) := fun h => h2 ⟨h.2, h.1⟩
        simp only [h1', h2', if_false]
        rw [if_neg]; · norm_num
        rintro (h | h)
        · exact h1 h
        · exact h2 h
theorem laplacianForm_indicator {a c : V} (hac : a ≠ c) (x : V → ℝ) :
    laplacianForm (fun e : EdgeSlot V => if e.1 = s(a, c) then (1:ℝ) else 0) x = (x a - x c) ^ 2 := by
  unfold laplacianForm SpectralSparsify.Sampling.lapForm
  simp only [pairWeight_indicator hac, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
theorem lift_map_mk {X : Type*} (π : X ≃ V) (sw : X → X → ℝ) (hsw : ∀ p p', sw p p' = sw p' p)
    (u v : V) : Sym2.lift ⟨sw, hsw⟩ ((s(u, v)).map π.symm) = sw (π.symm u) (π.symm v) := by
  simp [Sym2.map_mk]
theorem lap_base_le {X : Type*} [Fintype X] (π : X ≃ V) (sw : X → X → ℝ)
    (hsw : ∀ p p', sw p p' = sw p' p) (hsw0 : ∀ p p', 0 ≤ sw p p') (z : EdgeSlot V → ℝ)
    (hz : ∀ e, z e ≤ 3 / 2) (ψ : X → ℝ) :
    laplacianForm (fun e => Sym2.lift ⟨sw, hsw⟩ (e.1.map π.symm) * z e) (ψ ∘ π.symm) ≤
      3 / 4 * ∑ p, ∑ p', sw p p' * (ψ p - ψ p') ^ 2 := by
  unfold laplacianForm SpectralSparsify.Sampling.lapForm
  have hterm : ∀ u v : V,
      pairWeight (fun e => Sym2.lift ⟨sw, hsw⟩ (e.1.map π.symm) * z e) u v *
        ((ψ ∘ π.symm) u - (ψ ∘ π.symm) v) ^ 2 ≤
      3 / 2 * (sw (π.symm u) (π.symm v) * (ψ (π.symm u) - ψ (π.symm v)) ^ 2) := by
    intro u v
    unfold pairWeight
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, dite_false, Function.comp]
      rw [lift_map_mk]
      have h0 := hsw0 (π.symm u) (π.symm v)
      have hzz := hz ⟨s(u, v), by simpa using huv⟩
      have hd := sq_nonneg (ψ (π.symm u) - ψ (π.symm v))
      nlinarith [mul_nonneg h0 hd]
  have hsum : ∑ p, ∑ p', sw p p' * (ψ p - ψ p') ^ 2 =
      ∑ u : V, ∑ v : V, sw (π.symm u) (π.symm v) * (ψ (π.symm u) - ψ (π.symm v)) ^ 2 := by
    rw [← π.symm.sum_comp]
    apply Finset.sum_congr rfl; intro u _
    rw [← π.symm.sum_comp]
  rw [hsum]
  calc 1 / 2 * ∑ u, ∑ v, _ ≤ 1 / 2 * ∑ u : V, ∑ v : V,
        3 / 2 * (sw (π.symm u) (π.symm v) * (ψ (π.symm u) - ψ (π.symm v)) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
    _ = _ := by simp only [← Finset.mul_sum]; ring
noncomputable def psiA (ℓ b : ℕ) : AnchSlot ℓ b → ℝ := Sum.elim (fun _ => 0) (psiR ℓ b)
theorem anchSlotWeight_nonneg (ℓ b : ℕ) {wint : ℝ} (hw : 0 ≤ wint) (p p' : AnchSlot ℓ b) :
    0 ≤ anchSlotWeight ℓ b wint p p' := by
  cases p <;> cases p' <;> simp only [anchSlotWeight, le_refl, hw]
  unfold slotWeight; split_ifs
  · exact hw
  · positivity
theorem slotWeight_nonneg (ℓ b : ℕ) {wint : ℝ} (hw : 0 ≤ wint) (p p' : Fin ℓ × Fin b) :
    0 ≤ slotWeight ℓ b wint p p' := by
  unfold slotWeight; split_ifs
  · exact hw
  · positivity
theorem anch_energy_le {ℓ b : ℕ} [NeZero ℓ] (wint : ℝ) :
    ∑ p : AnchSlot ℓ b, ∑ p' : AnchSlot ℓ b,
      anchSlotWeight ℓ b wint p p' * (psiA ℓ b p - psiA ℓ b p') ^ 2 ≤ 1 := by
  simp only [Fintype.sum_sum_type, anchSlotWeight, psiA, Sum.elim_inl, Sum.elim_inr, sub_self,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero]
  exact ring_energy_le wint
theorem halfBlock_val {ℓ : ℕ} [NeZero ℓ] : ((halfBlock ℓ : Fin ℓ) : ℕ) = ℓ / 2 := by
  unfold halfBlock
  rw [Fin.val_ofNat]
  exact Nat.mod_eq_of_lt (Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne ℓ)) (by norm_num))
theorem psiR_zero {ℓ b : ℕ} [NeZero ℓ] (j : Fin b) : psiR ℓ b (0, j) = 0 := by
  simp [psiR]
theorem psiR_half {ℓ b : ℕ} [NeZero ℓ] (hℓe : Even ℓ) (j : Fin b) :
    psiR ℓ b (halfBlock ℓ, j) = 1 := by
  obtain ⟨k, hk⟩ := hℓe
  have hk0 : k ≠ 0 := by intro h; subst h; simp at hk; exact NeZero.ne ℓ hk
  simp only [psiR, halfBlock_val]
  have : ℓ / 2 = k := by omega
  rw [this, show ℓ - k = k by omega, min_self, hk]
  push_cast
  field_simp
  ring
theorem halfBlock_ne_zero {ℓ : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) : halfBlock ℓ ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [halfBlock_val] at this
  simp at this; omega
theorem test_of_approx {W : EdgeSlot V → ℝ} {φ : V → ℝ} {L : Matrix V V ℝ}
    (hL : IsSpectralApprox (1 / 100) W L) (yes : Bool)
    (hno : yes = false → laplacianForm W φ ≤ 3 / 4)
    (hyes : yes = true → 1 ≤ laplacianForm W φ) :
    (7 / 8 < φ ⬝ᵥ (L *ᵥ φ)) ↔ yes = true := by
  obtain ⟨h1, h2⟩ := hL.2 φ
  cases yes
  · have := hno rfl
    simp only [Bool.false_eq_true, iff_false, not_lt]
    linarith
  · have := hyes rfl
    simp only [iff_true]
    linarith
theorem anch_lap_bounds {ℓ b : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) (hℓe : Even ℓ) (jx jy : Fin b)
    (π : AnchSlot ℓ b ≃ V) (z : EdgeSlot V → ℝ) (hz : ∀ e, z e ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (yes : Bool) :
    (yes = false → laplacianForm (anchInput ℓ b jx jy π yes z) (psiA ℓ b ∘ π.symm) ≤ 3 / 4) ∧
    (yes = true → 1 ≤ laplacianForm (anchInput ℓ b jx jy π yes z) (psiA ℓ b ∘ π.symm)) := by
  set W : ℝ := (((2 * ℓ * b : ℕ) : ℝ) ^ 2) with hW
  have hW0 : 0 ≤ W := by positivity
  have hbase : (fun e => anchBaseWeight ℓ b π e * z e) =
      fun e => Sym2.lift ⟨anchSlotWeight ℓ b W, anchSlotWeight_comm ℓ b W⟩ (e.1.map π.symm) * z e := by
    rfl
  have hle : laplacianForm (fun e => anchBaseWeight ℓ b π e * z e) (psiA ℓ b ∘ π.symm) ≤ 3 / 4 := by
    rw [hbase]
    refine (lap_base_le π _ _ (anchSlotWeight_nonneg ℓ b hW0) z (fun e => (hz e).2) _).trans ?_
    have := anch_energy_le (ℓ := ℓ) (b := b) W
    linarith
  have hge : 0 ≤ laplacianForm (fun e => anchBaseWeight ℓ b π e * z e) (psiA ℓ b ∘ π.symm) := by
    apply laplacianForm_nonneg
    intro e
    change 0 ≤ Sym2.lift ⟨anchSlotWeight ℓ b W, anchSlotWeight_comm ℓ b W⟩ (e.1.map π.symm) * z e
    apply mul_nonneg _ (le_trans (by norm_num) (hz e).1)
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h u v => simp only [lift_map_mk]; exact anchSlotWeight_nonneg ℓ b hW0 _ _
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · subst hy
    have : anchInput ℓ b jx jy π false z = fun e => anchBaseWeight ℓ b π e * z e := by
      funext e; simp [anchInput]
    rw [this]; exact hle
  · subst hy
    have hne : π (.inr (0, jx)) ≠ π (.inr (halfBlock ℓ, jy)) := by
      intro h; have := π.injective h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
      exact halfBlock_ne_zero hℓ this.1.symm
    have : anchInput ℓ b jx jy π true z = (fun e => anchBaseWeight ℓ b π e * z e) +
        (fun e : EdgeSlot V => if e.1 = s(π (.inr (0, jx)), π (.inr (halfBlock ℓ, jy))) then 1 else 0) := by
      funext e; simp [anchInput, anchQuery]
    rw [this, laplacianForm_add, laplacianForm_indicator hne]
    have hx : (psiA ℓ b ∘ π.symm) (π (.inr (0, jx))) = 0 := by
      simp [psiA, psiR_zero]
    have hy : (psiA ℓ b ∘ π.symm) (π (.inr (halfBlock ℓ, jy))) = 1 := by
      simp [psiA, psiR_half hℓe]
    rw [hx, hy]
    linarith
theorem ring_lap_bounds {ℓ b : ℕ} [NeZero ℓ] (hℓ : 2 ≤ ℓ) (hℓe : Even ℓ) (jx jy : Fin b)
    {R : Type*} [Fintype R] [DecidableEq R]
    (σ : Fin ℓ × Fin b ≃ R) (z : EdgeSlot R → ℝ) (hz : ∀ e, z e ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (yes : Bool) :
    (yes = false → laplacianForm (ringInput ℓ b jx jy σ yes z) (psiR ℓ b ∘ σ.symm) ≤ 3 / 4) ∧
    (yes = true → 1 ≤ laplacianForm (ringInput ℓ b jx jy σ yes z) (psiR ℓ b ∘ σ.symm)) := by
  set W : ℝ := (((ℓ * b : ℕ) : ℝ) ^ 2) with hW
  have hW0 : 0 ≤ W := by positivity
  have hbase : (fun e => ringBaseWeight ℓ b W σ e * z e) =
      fun e => Sym2.lift ⟨slotWeight ℓ b W, slotWeight_comm ℓ b W⟩ (e.1.map σ.symm) * z e := by
    rfl
  have hle : laplacianForm (fun e => ringBaseWeight ℓ b W σ e * z e) (psiR ℓ b ∘ σ.symm) ≤ 3 / 4 := by
    rw [hbase]
    refine (lap_base_le σ _ _ (slotWeight_nonneg ℓ b hW0) z (fun e => (hz e).2) _).trans ?_
    have := ring_energy_le (ℓ := ℓ) (b := b) W
    linarith
  have hge : 0 ≤ laplacianForm (fun e => ringBaseWeight ℓ b W σ e * z e) (psiR ℓ b ∘ σ.symm) := by
    apply laplacianForm_nonneg
    intro e
    change 0 ≤ Sym2.lift ⟨slotWeight ℓ b W, slotWeight_comm ℓ b W⟩ (e.1.map σ.symm) * z e
    apply mul_nonneg _ (le_trans (by norm_num) (hz e).1)
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h u v => simp only [lift_map_mk]; exact slotWeight_nonneg ℓ b hW0 _ _
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · subst hy
    have : ringInput ℓ b jx jy σ false z = fun e => ringBaseWeight ℓ b W σ e * z e := by
      funext e; simp [ringInput, hW]
    rw [this]; exact hle
  · subst hy
    have hne : σ (0, jx) ≠ σ (halfBlock ℓ, jy) := by
      intro h; have := σ.injective h
      simp only [Prod.mk.injEq] at this
      exact halfBlock_ne_zero hℓ this.1.symm
    have : ringInput ℓ b jx jy σ true z = (fun e => ringBaseWeight ℓ b W σ e * z e) +
        (fun e : EdgeSlot R => if e.1 = s(σ (0, jx), σ (halfBlock ℓ, jy)) then 1 else 0) := by
      funext e; simp [ringInput, ringQuery, hW]
    rw [this, laplacianForm_add, laplacianForm_indicator hne]
    have hx : (psiR ℓ b ∘ σ.symm) (σ (0, jx)) = 0 := by simp [psiR_zero]
    have hy : (psiR ℓ b ∘ σ.symm) (σ (halfBlock ℓ, jy)) = 1 := by simp [psiR_half hℓe]
    rw [hx, hy]
    linarith
end lap
theorem noiseDensity_nonneg (z : ℝ) : 0 ≤ noiseDensity z := by
  unfold noiseDensity; apply Set.indicator_nonneg; intro z _; positivity
theorem integral_noiseDensity : ∫ z, noiseDensity z = 1 := by
  unfold noiseDensity
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  set F : ℝ → ℝ := fun x => 30 * ((x - 1/2) ^ 3 / 3 - (x - 1/2) ^ 4 / 2 + (x - 1/2) ^ 5 / 5)
  have hF : ∀ x ∈ Set.uIcc (1/2 : ℝ) (3/2),
      HasDerivAt F (30 * (x - 1 / 2) ^ 2 * (3 / 2 - x) ^ 2) x := by
    intro x _
    have h1 := ((hasDerivAt_id' x).sub_const (1/2:ℝ))
    have := ((((h1.pow 3).div_const 3).sub ((h1.pow 4).div_const 2)).add
      ((h1.pow 5).div_const 5)).const_mul 30
    refine this.congr_deriv ?_
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun x : ℝ => 30 * (x - 1 / 2) ^ 2 * (3 / 2 - x) ^ 2).intervalIntegrable _ _)]
  simp only [F]; norm_num
theorem integrable_noiseDensity : Integrable noiseDensity := by
  unfold noiseDensity
  exact ((by fun_prop : Continuous fun x : ℝ => 30 * (x - 1 / 2) ^ 2 * (3 / 2 - x) ^ 2).integrableOn_Icc).integrable_indicator
    measurableSet_Icc
instance noiseLaw_prob : IsProbabilityMeasure noiseLaw := by
  constructor
  rw [noiseLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_noiseDensity
      (Filter.Eventually.of_forall noiseDensity_nonneg), integral_noiseDensity, ENNReal.ofReal_one]
theorem noiseLaw_Icc : noiseLaw (Set.Icc (1 / 2 : ℝ) (3 / 2)) = 1 := by
  rw [← prob_compl_eq_zero_iff measurableSet_Icc, noiseLaw,
    withDensity_apply _ measurableSet_Icc.compl]
  rw [setLIntegral_congr_fun measurableSet_Icc.compl (g := fun _ => 0)]
  · simp
  · intro x hx; simp only [noiseDensity]; rw [Set.indicator_of_notMem hx]; simp
instance noiseProd_prob (E : Type*) [Fintype E] : IsProbabilityMeasure (noiseProd E) := by
  unfold noiseProd; infer_instance
theorem noiseProd_good (E : Type*) [Fintype E] :
    noiseProd E {z | ∀ e, z e ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)} = 1 := by
  have : {z : E → ℝ | ∀ e, z e ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)} =
      Set.pi Set.univ (fun _ => Set.Icc (1 / 2 : ℝ) (3 / 2)) := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_imp_iff]
  rw [this, noiseProd, Measure.pi_pi]
  simp only [noiseLaw_Icc, Finset.prod_const_one]
theorem measurableSet_good (E : Type*) [Fintype E] :
    MeasurableSet {z : E → ℝ | ∀ e, z e ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)} := by
  have : {z : E → ℝ | ∀ e, z e ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)} =
      Set.pi Set.univ (fun _ => Set.Icc (1 / 2 : ℝ) (3 / 2)) := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_imp_iff]
  rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
theorem lintegral_ge_of_good (E : Type*) [Fintype E] (f : (E → ℝ) → ℝ≥0∞) (c : ℝ≥0∞)
    (hf : ∀ z, (∀ e, z e ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) → c ≤ f z) :
    c ≤ ∫⁻ z, f z ∂(noiseProd E) := by
  calc c = ∫⁻ z, Set.indicator {z : E → ℝ | ∀ e, z e ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)} (fun _ => c) z
        ∂(noiseProd E) := by
        rw [lintegral_indicator_const (measurableSet_good E), noiseProd_good, mul_one]
    _ ≤ _ := by
        apply lintegral_mono; intro z
        by_cases hz : ∀ e, z e ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)
        · rw [Set.indicator_of_mem (by exact hz)]; exact hf z hz
        · rw [Set.indicator_of_notMem (by exact hz)]; exact bot_le
noncomputable def tstF {V : Type*} [Fintype V] (φ : V → ℝ) (L : V → V → ℝ) : Bool :=
  decide (7 / 8 < φ ⬝ᵥ (Matrix.of L *ᵥ φ))
theorem measurable_tstF {V : Type*} [Fintype V] (φ : V → ℝ) : Measurable (tstF φ) := by
  have hg : Measurable fun L : V → V → ℝ => φ ⬝ᵥ (Matrix.of L *ᵥ φ) := by
    simp only [dotProduct, mulVec, Matrix.of_apply]
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul
      (Finset.measurable_sum _ fun j _ => by fun_prop)
  apply measurable_to_countable'
  intro x
  have hs : MeasurableSet {L : V → V → ℝ | 7 / 8 < φ ⬝ᵥ (Matrix.of L *ᵥ φ)} :=
    measurableSet_lt measurable_const hg
  cases x
  · have : tstF φ ⁻¹' {false} = {L : V → V → ℝ | 7 / 8 < φ ⬝ᵥ (Matrix.of L *ᵥ φ)}ᶜ := by
      ext L; simp [tstF]
    rw [this]; exact hs.compl
  · have : tstF φ ⁻¹' {true} = {L : V → V → ℝ | 7 / 8 < φ ⬝ᵥ (Matrix.of L *ᵥ φ)} := by
      ext L; simp [tstF]
    rw [this]; exact hs
theorem measurable_sketch_input {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (S : LinearSketch V N Ω) {Z : Type*} [MeasurableSpace Z]
    (g : Z → EdgeSlot V → ℝ) (hg : ∀ e, Measurable fun z => g z e) :
    Measurable fun p : Ω × Z => Matrix.of (S.A p.1) *ᵥ g p.2 := by
  apply measurable_pi_lambda
  intro r
  simp only [mulVec, dotProduct, Matrix.of_apply]
  exact Finset.measurable_sum _ fun e _ =>
    ((measurable_pi_apply e).comp ((measurable_pi_apply r).comp (S.measurable_A.comp measurable_fst))).mul
      ((hg e).comp measurable_snd)
theorem measurableSet_test {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (S : LinearSketch V N Ω) {Z : Type*} [MeasurableSpace Z]
    (g : Z → EdgeSlot V → ℝ) (hg : ∀ e, Measurable fun z => g z e) (φ : V → ℝ) (yes : Bool) :
    MeasurableSet {p : Ω × Z | tstF φ (S.D p.1 (Matrix.of (S.A p.1) *ᵥ g p.2)) = yes} := by
  have h1 : Measurable fun p : Ω × Z => (p.1, Matrix.of (S.A p.1) *ᵥ g p.2) :=
    measurable_fst.prodMk (measurable_sketch_input S g hg)
  have h2 : Measurable fun p : Ω × Z => S.D p.1 (Matrix.of (S.A p.1) *ᵥ g p.2) :=
    S.measurable_D.comp h1
  exact (measurable_tstF φ).comp h2 (measurableSet_singleton yes)
theorem sub_le_tvDist {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : Set α} (hM : MeasurableSet M) :
    (μ M).toReal - (ν M).toReal ≤ FoundationsRL.DECLower.tvDist μ ν := by
  unfold FoundationsRL.DECLower.tvDist
  have hb : BddAbove (Set.range fun s : {s : Set α // MeasurableSet s} =>
      |(μ s.1).toReal - (ν s.1).toReal|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    have h1 : (μ s.1).toReal ≤ 1 := by
      have := prob_le_one (μ := μ) (s := s.1); exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have h2 : (ν s.1).toReal ≤ 1 := by
      have := prob_le_one (μ := ν) (s := s.1); exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    have := ENNReal.toReal_nonneg (a := μ s.1)
    have := ENNReal.toReal_nonneg (a := ν s.1)
    rw [abs_le]; constructor <;> linarith
  exact (le_abs_self _).trans (le_ciSup hb ⟨M, hM⟩)
theorem min_ten_toReal (L : ℝ≥0∞) : (min 1 (10 * L)).toReal ≤ 10 * (min 1 L).toReal := by
  have h : min 1 (10 * L) ≤ 10 * min 1 L := by
    rcases le_total L 1 with h | h
    · rw [min_eq_right h]; exact min_le_right _ _
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by norm_num)
  have hne : (10 : ℝ≥0∞) * min 1 L ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (ne_top_of_le_ne_top
    ENNReal.one_ne_top (min_le_left _ _))
  calc (min 1 (10 * L)).toReal ≤ (10 * min 1 L).toReal := ENNReal.toReal_mono hne h
    _ = 10 * (min 1 L).toReal := by rw [ENNReal.toReal_mul]; norm_num
theorem sqrt_le_amgm (y δ : ℝ) (hy : 0 ≤ y) (hδ : 0 < δ) : Real.sqrt y ≤ (y / δ + δ) / 2 := by
  have h := Real.sq_sqrt hy
  have h0 := Real.sqrt_nonneg y
  rw [div_add' _ _ _ hδ.ne', div_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.sqrt y - δ)]
theorem sum_sqrt_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i ≤ Fintype.card ι / 100) :
    ∑ i, Real.sqrt (10 * x i) ≤ 32 / 100 * Fintype.card ι := by
  calc ∑ i, Real.sqrt (10 * x i) ≤ ∑ i, ((10 * x i) / (32 / 100) + 32 / 100) / 2 :=
        Finset.sum_le_sum fun i _ => sqrt_le_amgm _ _ (by linarith [hx i]) (by norm_num)
    _ = (10 / (32 / 100) * ∑ i, x i + 32 / 100 * Fintype.card ι) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1; congr 1
        · apply Finset.sum_congr rfl; intro i _; ring
        · ring
    _ ≤ 32 / 100 * Fintype.card ι := by nlinarith [hs]
theorem lev_congr_subtype {E m : Type*} [Fintype E] (p q : E → Prop) [ip : DecidablePred p]
    [iq : DecidablePred q] (h : ∀ e, p e ↔ q e) (U : E → m → ℝ) (v : m → ℝ) :
    lev (fun e : {e // p e} => U e.1) v = lev (fun e : {e // q e} => U e.1) v := by
  have : p = q := funext fun e => propext (h e)
  subst this
  have : ip = iq := Subsingleton.elim _ _
  subst this
  rfl
end WeightedSpectralSketch.LowerBound.ANCAux
open MeasureTheory Matrix
open scoped ENNReal
open WeightedSpectralSketch.LowerBound
theorem solution {ℓ b : ℕ} [NeZero ℓ] (hb : 1 ≤ b) (hℓ : 2 ≤ ℓ) (hℓe : Even ℓ)
    {R : Type*} [Fintype R] [DecidableEq R] (hR : Fintype.card R = ℓ * b) (jx jy : Fin b)
    {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : LinearSketch R N Ω)
    (hS : ∀ w ∈ ringSupport ℓ b R jx jy, (99 / 100 : ℝ≥0∞) ≤ successProb P S (1 / 100) w) :
    ∃ T : (Fin ℓ × Fin b ≃ R) → (R → R → ℝ) → Bool, (∀ σ, Measurable (T σ)) ∧
      ∀ yes : Bool, (99 / 100 : ℝ≥0∞) ≤ ringTestSuccess ℓ b jx jy P S T yes := by
  classical
  refine ⟨fun σ L => ANCAux.tstF (ANCAux.psiR ℓ b ∘ σ.symm) L,
    fun σ => ANCAux.measurable_tstF _, fun yes => ?_⟩
  unfold ringTestSuccess
  set K := Fintype.card (Fin ℓ × Fin b ≃ R) with hK
  have hKpos : 0 < K := by
    have : Fintype.card (Fin ℓ × Fin b) = Fintype.card R := by simp [hR]
    exact Fintype.card_pos_iff.mpr ⟨Fintype.equivOfCardEq this⟩
  have each : ∀ σ : Fin ℓ × Fin b ≃ R, (99 / 100 : ℝ≥0∞) ≤ ∫⁻ z, P {ω |
      ANCAux.tstF (ANCAux.psiR ℓ b ∘ σ.symm) (S.D ω (Matrix.of (S.A ω) *ᵥ
        ringInput ℓ b jx jy σ yes z)) = yes} ∂(noiseProd (EdgeSlot R)) := by
    intro σ
    apply ANCAux.lintegral_ge_of_good
    intro z hz
    refine (hS _ ⟨σ, yes, z, hz, rfl⟩).trans (measure_mono ?_)
    intro ω hω
    have hb' := ANCAux.ring_lap_bounds hℓ hℓe jx jy σ z hz yes
    have key := ANCAux.test_of_approx hω yes hb'.1 hb'.2
    show ANCAux.tstF _ _ = yes
    unfold ANCAux.tstF
    cases yes
    · simpa using key
    · simpa using key
  have hsum : (K : ℝ≥0∞) * (99 / 100) ≤ ∑ σ : Fin ℓ × Fin b ≃ R, ∫⁻ z, P {ω |
      ANCAux.tstF (ANCAux.psiR ℓ b ∘ σ.symm) (S.D ω (Matrix.of (S.A ω) *ᵥ
        ringInput ℓ b jx jy σ yes z)) = yes} ∂(noiseProd (EdgeSlot R)) := by
    calc (K : ℝ≥0∞) * (99 / 100) = ∑ _σ : Fin ℓ × Fin b ≃ R, (99 / 100 : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun σ _ => each σ
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by exact_mod_cast hKpos.ne'
  calc (99 / 100 : ℝ≥0∞) = (K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) * (99 / 100)) := by
        rw [ENNReal.inv_mul_cancel_left hK0 (ENNReal.natCast_ne_top K)]
    _ ≤ _ := by gcongr

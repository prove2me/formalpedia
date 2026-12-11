-- Prove2me | solution 1 for MFInterchange.corollary_C_7
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:34:13.81017+00:00
-- url     : https://prove2.me/submissions/e9e1ea6b-6d40-4774-accf-fa0cde95e417

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_ae.hex_c4.Thm_MFInterchange_lemma_C_6
open Matrix Filter Topology MFInterchange

namespace C7Aux

lemma negMulLog_le_one (x : ℝ) (hx : 0 ≤ x) : Real.negMulLog x ≤ 1 := by
  rcases hx.lt_or_eq with h | h
  · have := Real.one_sub_inv_le_log_of_pos h
    have h2 : x * (1 - x⁻¹) = x - 1 := by field_simp
    have h3 := mul_le_mul_of_nonneg_left this h.le
    simp only [Real.negMulLog]
    nlinarith
  · subst h; simp

lemma pos_of_max (d : ℕ) (hd : 1 ≤ d) (β : ℝ) (hβ : 0 < β) (x : Fin d → ℝ)
    (hx : x ∈ orderedSimplex d)
    (hmax : IsLocalMaxOn (Fβ β) (orderedSimplex d) x) : ∀ i, 0 < x i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨l0, hl0⟩ := hcon
  have hx0 : x l0 = 0 := le_antisymm hl0 (hx.2.1 l0)
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hxle : ∀ i, x i ≤ 1 := fun i => by
    rw [← hx.2.2]; exact Finset.single_le_sum (fun j _ => hx.2.1 j) (Finset.mem_univ i)
  let y : ℝ → Fin d → ℝ := fun e i => (1 - e) * x i + e * (1 / d)
  have hcont : Continuous y := by
    refine continuous_pi fun i => ?_
    simp only [y]; fun_prop
  have hy0 : y 0 = x := by funext i; simp [y]
  have hmem : ∀ e, 0 ≤ e → e ≤ 1 → y e ∈ orderedSimplex d := by
    intro e he0 he1
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij; simp only [y]; have := hx.1 hij
      have : 0 ≤ 1 - e := by linarith
      nlinarith
    · intro i; simp only [y]; have := hx.2.1 i
      have : 0 ≤ 1 - e := by linarith
      positivity
    · simp only [y]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
  have htend : Tendsto y (𝓝[>] 0) (𝓝[orderedSimplex d] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto y (𝓝[>] 0) (𝓝 (y 0)) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      rwa [hy0] at this
    · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with e he
      exact hmem e he.1.le he.2.le
  have h1 : ∀ᶠ e in 𝓝[>] (0:ℝ), Fβ β (y e) ≤ Fβ β x := htend.eventually hmax
  have hpos : (0:ℝ) < min 1 (Real.exp (-(d * (d + β)))) := lt_min (by norm_num) (Real.exp_pos _)
  have h2 : ∀ᶠ e in 𝓝[>] (0:ℝ), Fβ β x < Fβ β (y e) := by
    filter_upwards [Ioo_mem_nhdsGT hpos] with e he
    have he0 := he.1
    have he1 : e < 1 := he.2.trans_le (min_le_left _ _)
    have he2 : e < Real.exp (-(d * (d + β))) := he.2.trans_le (min_le_right _ _)
    have hloge : Real.log e < -(d * (d + β)) := by
      rw [Real.log_lt_iff_lt_exp he0]; exact he2
    have hdiff : Fβ β (y e) - Fβ β x = β / 2 * ∑ i, ((y e i) ^ 2 - (x i) ^ 2) +
        ∑ i, (Real.negMulLog (y e i) - Real.negMulLog (x i)) := by
      simp only [Fβ, entropy, Finset.sum_sub_distrib]; ring
    -- quadratic part
    have hq : ∀ i, -(2 * e * x i) ≤ (y e i) ^ 2 - (x i) ^ 2 := by
      intro i
      have hxi := hx.2.1 i
      have hxi1 := hxle i
      have hyi : (1 - e) * x i ≤ y e i := by
        simp only [y]; have : 0 ≤ e * (1 / (d:ℝ)) := by positivity
        linarith
      have h0 : 0 ≤ (1 - e) * x i := mul_nonneg (by linarith) hxi
      have := mul_le_mul hyi hyi h0 (h0.trans hyi)
      have hxx : x i * x i ≤ x i := by nlinarith
      have hexx : e * (x i * x i) ≤ e * x i := mul_le_mul_of_nonneg_left hxx he0.le
      have hsq : 0 ≤ e ^ 2 * x i ^ 2 := by positivity
      generalize y e i = w at *
      nlinarith
    have hQ : -(2 * e) ≤ ∑ i, ((y e i) ^ 2 - (x i) ^ 2) := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hq i)
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hx.2.2] at this
      linarith
    -- entropy part
    have hE : ∀ i, -e ≤ Real.negMulLog (y e i) - Real.negMulLog (x i) := by
      intro i
      have hc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (hx.2.1 i))
        (Set.mem_Ici.mpr (show (0:ℝ) ≤ 1 / d by positivity))
        (show 0 ≤ 1 - e by linarith) he0.le (by ring)
      simp only [smul_eq_mul] at hc
      have hn : 0 ≤ Real.negMulLog (1 / d) := Real.negMulLog_nonneg (by positivity)
        (by rw [div_le_one hdpos]; exact_mod_cast hd)
      have hn1 := negMulLog_le_one (x i) (hx.2.1 i)
      have : e * Real.negMulLog (1 / d) ≥ 0 := mul_nonneg he0.le hn
      have : e * Real.negMulLog (x i) ≤ e := by nlinarith
      simp only [y]
      nlinarith
    have hyl0 : y e l0 = e / d := by simp only [y, hx0]; ring
    have hEl0 : Real.negMulLog (y e l0) - Real.negMulLog (x l0) = e / d * (Real.log d - Real.log e) := by
      rw [hyl0, hx0, Real.negMulLog_zero, Real.negMulLog, Real.log_div he0.ne' hdpos.ne']; ring
    have hES : e / d * (Real.log d - Real.log e) - (d - 1) * e ≤
        ∑ i, (Real.negMulLog (y e i) - Real.negMulLog (x i)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l0), hEl0]
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ.erase l0) => hE i)
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd] at this
      push_cast at this
      linarith
    have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
    have hkey : e * (d + β) < e / d * (Real.log d - Real.log e) := by
      have : d * (d + β) < Real.log d - Real.log e := by linarith
      have h3 : e / d * (d * (d + β)) = e * (d + β) := by field_simp
      rw [← h3]
      exact mul_lt_mul_of_pos_left this (by positivity)
    nlinarith
  obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
  linarith


lemma deriv_zero (d : ℕ) (β : ℝ) (x v : Fin d → ℝ) (hpos : ∀ i, 0 < x i)
    (hmax : IsLocalMaxOn (Fβ β) (orderedSimplex d) x)
    (hev : ∀ᶠ t in 𝓝 (0:ℝ), x + t • v ∈ orderedSimplex d) :
    ∑ i, (β * x i - Real.log (x i) - 1) * v i = 0 := by
  let h : ℝ → ℝ := fun t => Fβ β (x + t • v)
  have hloc : IsLocalMax h 0 := by
    have htend : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝[orderedSimplex d] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hev⟩
      have : Continuous (fun t : ℝ => x + t • v) := by fun_prop
      simpa using this.tendsto 0
    have := htend.eventually hmax
    filter_upwards [this] with t ht
    simpa [h] using ht
  have hder : HasDerivAt h (∑ i, (β * x i - Real.log (x i) - 1) * v i) 0 := by
    have e : h = fun t => β / 2 * ∑ i, (x i + t * v i) ^ 2 +
        ∑ i, Real.negMulLog (x i + t * v i) := by
      funext t; simp [h, Fβ, entropy]
    rw [e]
    have hlin : ∀ i, HasDerivAt (fun t => x i + t * v i) (v i) 0 := fun i => by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i)
    have h1 : HasDerivAt (fun t => ∑ i, (x i + t * v i) ^ 2) (∑ i, 2 * x i * v i) 0 := by
      have hi : ∀ i, HasDerivAt (fun t => (x i + t * v i) ^ 2) (2 * x i * v i) 0 := fun i => by
        have := (hlin i).fun_pow 2
        simpa using this
      exact HasDerivAt.fun_sum (fun i _ => hi i)
    have h2 : HasDerivAt (fun t => ∑ i, Real.negMulLog (x i + t * v i))
        (∑ i, (-Real.log (x i) - 1) * v i) 0 := by
      have hi : ∀ i, HasDerivAt (fun t => Real.negMulLog (x i + t * v i))
          ((-Real.log (x i) - 1) * v i) 0 := fun i => by
        have hn := Real.hasDerivAt_negMulLog (x := x i + 0 * v i) (by simpa using (hpos i).ne')
        have := hn.comp (0:ℝ) (hlin i)
        simpa [Function.comp_def] using this
      exact HasDerivAt.fun_sum (fun i _ => hi i)
    refine ((h1.const_mul (β / 2)).add h2).congr_deriv ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  exact hloc.hasDerivAt_eq_zero hder

lemma sum_ite_const {d : ℕ} (x : Fin d → ℝ) (a c : ℝ) :
    ∑ l, (if x l = a then c else 0) = ((Finset.univ.filter (fun l => x l = a)).card : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma lagrange (d : ℕ) (β : ℝ) (x : Fin d → ℝ) (hx : x ∈ orderedSimplex d)
    (hpos : ∀ i, 0 < x i) (hmax : IsLocalMaxOn (Fβ β) (orderedSimplex d) x) (i j : Fin d) :
    β * x i - Real.log (x i) = β * x j - Real.log (x j) := by
  classical
  set a := x i with ha
  set b := x j with hb
  by_cases hab : a = b
  · rw [hab]
  set Na : ℝ := ((Finset.univ.filter (fun l => x l = a)).card : ℝ) with hNa
  set Nb : ℝ := ((Finset.univ.filter (fun l => x l = b)).card : ℝ) with hNb
  have hNa0 : 0 < Na := by
    rw [hNa]; exact_mod_cast Finset.card_pos.mpr ⟨i, by simp [ha]⟩
  have hNb0 : 0 < Nb := by
    rw [hNb]; exact_mod_cast Finset.card_pos.mpr ⟨j, by simp [hb]⟩
  let v : Fin d → ℝ := fun l => (if x l = a then Nb else 0) - (if x l = b then Na else 0)
  have hvsum : ∑ l, v l = 0 := by
    simp only [v]
    rw [Finset.sum_sub_distrib, sum_ite_const, sum_ite_const, ← hNa, ← hNb]; ring
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), x + t • v ∈ orderedSimplex d := by
    have hA : ∀ᶠ t in 𝓝 (0:ℝ), ∀ l m : Fin d, l ≤ m → x m + t * v m ≤ x l + t * v l := by
      rw [Filter.eventually_all]; intro l
      rw [Filter.eventually_all]; intro m
      by_cases hlm : l ≤ m
      · by_cases hxlm : x l = x m
        · have hv : v l = v m := by simp only [v, hxlm]
          exact Filter.Eventually.of_forall fun t _ => by rw [hv, hxlm]
        · have hlt : x m < x l := lt_of_le_of_ne (hx.1 hlm) (Ne.symm hxlm)
          have := ContinuousAt.eventually_lt (f := fun t : ℝ => x m + t * v m)
            (g := fun t : ℝ => x l + t * v l) (x₀ := 0) (by fun_prop) (by fun_prop) (by simpa using hlt)
          filter_upwards [this] with t ht _
          exact ht.le
      · exact Filter.Eventually.of_forall fun t h => absurd h hlm
    have hP : ∀ᶠ t in 𝓝 (0:ℝ), ∀ l : Fin d, 0 < x l + t * v l := by
      rw [Filter.eventually_all]; intro l
      exact ContinuousAt.eventually_lt (f := fun _ : ℝ => (0:ℝ))
            (g := fun t : ℝ => x l + t * v l) (x₀ := 0) (by fun_prop) (by fun_prop) (by simpa using hpos l)
    filter_upwards [hA, hP] with t h1 h2
    refine ⟨fun l m hlm => by simpa using h1 l m hlm, fun l => by simpa using (h2 l).le, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hvsum, hx.2.2]; ring
  have hd := deriv_zero d β x v hpos hmax hev
  have e1 : ∑ l, (β * x l - Real.log (x l) - 1) * v l =
      ∑ l, (if x l = a then Nb * (β * a - Real.log a - 1) else 0) -
      ∑ l, (if x l = b then Na * (β * b - Real.log b - 1) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [v]
    split_ifs with h1 h2 h2
    · exact absurd (h1.symm.trans h2) hab
    · rw [h1]; ring
    · rw [h2]; ring
    · ring
  rw [e1, sum_ite_const, sum_ite_const, ← hNa, ← hNb] at hd
  have : Na * Nb * ((β * a - Real.log a) - (β * b - Real.log b)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (mul_pos hNa0 hNb0).ne'
  · linarith


lemma no_three (β p q r : ℝ) (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (h1 : β * p - Real.log p = β * q - Real.log q)
    (h2 : β * q - Real.log q = β * r - Real.log r) : False := by
  have hs := strictConcaveOn_log_Ioi.slope_anti_adjacent (Set.mem_Ioi.mpr hp)
    (Set.mem_Ioi.mpr (hp.trans (hpq.trans hqr))) hpq hqr
  have e1 : Real.log q - Real.log p = β * (q - p) := by linarith
  have e2 : Real.log r - Real.log q = β * (r - q) := by linarith
  rw [e1, e2, mul_div_assoc, mul_div_assoc, div_self (sub_pos.mpr hpq).ne',
    div_self (sub_pos.mpr hqr).ne'] at hs
  exact lt_irrefl _ hs

lemma sum_x (d k : ℕ) (hkd : k ≤ d) (a b : ℝ) :
    ∑ i : Fin d, (if (i : ℕ) < k then a else b) = (k : ℝ) * a + ((d : ℝ) - k) * b := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then a else b)]
  obtain ⟨m, rfl⟩ : ∃ m, d = k + m := ⟨d - k, by omega⟩
  rw [Finset.sum_range_add]
  rw [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi)),
    Finset.sum_congr rfl (fun i _ => if_neg (by omega : ¬ (k + i < k)))]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

lemma core (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (x : Fin d → ℝ)
    (hxS : x ∈ orderedSimplex d) (hmax : IsLocalMaxOn (Fβ β) (orderedSimplex d) x)
    (hu : x ≠ unif d) (hpos : ∀ i, 0 < x i)
    (hg : ∀ i j, β * x i - Real.log (x i) = β * x j - Real.log (x j)) :
    ∃ r : ℝ, 1 < r ∧ β = βd d r ∧ x = xr d r := by
  classical
  let i0 : Fin d := ⟨0, by omega⟩
  let iL : Fin d := ⟨d - 1, by omega⟩
  set a := x i0 with ha
  set b := x iL with hb
  have hbound : ∀ l, b ≤ x l ∧ x l ≤ a := fun l =>
    ⟨hxS.1 (show l ≤ iL from Fin.le_iff_val_le_val.mpr (by simp [iL]; omega)),
     hxS.1 (show i0 ≤ l from Fin.le_iff_val_le_val.mpr (by simp [i0]))⟩
  have htwo : ∀ l, x l = a ∨ x l = b := by
    intro l
    by_contra h
    push Not at h
    exact C7Aux.no_three β b (x l) a (hpos iL) (lt_of_le_of_ne (hbound l).1 (Ne.symm h.2))
      (lt_of_le_of_ne (hbound l).2 h.1) (hg iL l) (hg l i0)
  have hb0 : 0 < b := hpos iL
  have hab : b < a := by
    rcases (hbound i0).1.lt_or_eq with h | h
    · exact h
    · exfalso; apply hu
      have hall : ∀ l, x l = a := fun l => le_antisymm (hbound l).2 (by have hba : b = a := h.trans ha.symm; exact hba ▸ (hbound l).1)
      have hs := hxS.2.2
      simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have hdpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      funext l
      simp only [unif, hall]
      field_simp; linarith
  have hex : ∃ n, ∃ h : n < d, x ⟨n, h⟩ ≠ a := ⟨d - 1, by omega, hab.ne⟩
  set k := Nat.find hex with hk
  obtain ⟨hkd, hka⟩ := Nat.find_spec hex
  have hlt : ∀ l : Fin d, (l : ℕ) < k → x l = a := by
    intro l hl
    have := Nat.find_min hex hl
    push Not at this
    exact this l.2
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    apply hka
    have e : (⟨k, hkd⟩ : Fin d) = i0 := Fin.ext this
    rw [e]
  have hxk : x = fun l : Fin d => if (l : ℕ) < k then a else b := by
    funext l
    split_ifs with h
    · exact hlt l h
    · have h1 : x l ≤ x ⟨k, hkd⟩ := hxS.1 (Fin.le_iff_val_le_val.mpr (by simp; omega))
      have h2 : x ⟨k, hkd⟩ = b := (htwo _).resolve_left hka
      exact le_antisymm (h2 ▸ h1) (hbound l).1
  have hsum : (k : ℝ) * a + ((d : ℝ) - k) * b = 1 := by
    rw [← C7Aux.sum_x d k hkd.le a b, ← hxk]; exact hxS.2.2
  have hβeq : β = Real.log (a / b) / (a - b) := by
    have := hg i0 iL
    rw [Real.log_div (hb0.trans hab).ne' hb0.ne', eq_div_iff (sub_pos.mpr hab).ne']
    rw [← ha, ← hb] at this
    linarith
  rcases (show k = 1 ∨ 2 ≤ k by omega) with hk1 | hk2
  · refine ⟨a / b, (one_lt_div hb0).mpr hab, ?_, ?_⟩
    · have e1 : a / b + d - 1 = 1 / b := by
        rw [hk1] at hsum; push_cast at hsum
        field_simp; linarith
      have e2 : a / b - 1 = (a - b) / b := by field_simp
      rw [βd, e1, e2, hβeq]
      have : a - b ≠ 0 := (sub_pos.mpr hab).ne'
      field_simp
    · have e1 : a / b + d - 1 = 1 / b := by
        rw [hk1] at hsum; push_cast at hsum
        field_simp; linarith
      rw [hxk]
      funext l
      simp only [xr, e1, hk1]
      split_ifs with h1 h2 h2
      · field_simp
      · omega
      · omega
      · field_simp
  · exfalso
    have hd3 : 3 ≤ d := by omega
    have := (MFInterchange.lemma_C_6 d k hd3 hk2 hkd a b β hb0 hab hsum hβeq).2.2.1
    rw [hxk] at hmax
    exact this hmax

end C7Aux

theorem solution (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ : 0 < β) (x : Fin d → ℝ)
    (hx : x ∈ localMaxSet d β) (hu : x ≠ unif d) :
    ∃ r : ℝ, 1 < r ∧ β = βd d r ∧ x = xr d r := by
  obtain ⟨hxS, hmax⟩ := hx
  have hpos := C7Aux.pos_of_max d (by omega) β hβ x hxS hmax
  exact C7Aux.core d hd β x hxS hmax hu hpos (C7Aux.lagrange d β x hxS hpos hmax)

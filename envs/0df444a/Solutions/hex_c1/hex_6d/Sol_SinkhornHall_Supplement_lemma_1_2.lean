-- Prove2me | solution 1 for SinkhornHall.Supplement.lemma_1_2
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T19:30:48.313615+00:00
-- url     : https://prove2.me/submissions/32c5cc3b-8add-4002-9431-7c15ac10122d

import Mathlib
import Definitions.hex_db.hex_e9.Def_SinkhornHall_Analysis

open Finset Filter Topology SinkhornHall

private noncomputable def term (x r : ℝ) := x * (Real.log x - Real.log r)

private theorem kl_finite {ι : Type*} [Fintype ι] {x r : ι → ℝ}
    (hs : ∀ i, r i = 0 → x i = 0) :
    klDiv x r = ((∑ i, term (x i) (r i) : ℝ) : EReal) := by
  classical
  have hn : ¬ ∃ i, r i = 0 ∧ 0 < x i := by
    rintro ⟨i, h, hi⟩
    simpa [hs i h] using hi
  rw [klDiv, if_neg hn]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : x i = 0
  · simp [term, h]
  · rw [Real.log_div h (fun hr => h (hs i hr))]; rfl

private def mix (a b t : ℝ) := a + t * (b - a)

private noncomputable def zeromass (a b : ℝ) := if a = 0 then b else 0
private noncomputable def lin (a b r : ℝ) :=
  if a = 0 then term b r else (b - a) * (Real.log a - Real.log r + 1)
private noncomputable def major (a b r K t : ℝ) :=
  if a = 0 then t * (term b r + K * b) else term (mix a b t) r

private theorem major_deriv (a b r K : ℝ) :
    HasDerivAt (major a b r K) (lin a b r + K * zeromass a b) 0 := by
  by_cases h : a = 0
  · change HasDerivAt (fun t => major a b r K t) _ 0
    simpa [major, lin, zeromass, h] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (term b r + K * b))
  · have hmix : HasDerivAt (mix a b) (b - a) 0 := by
      change HasDerivAt (fun t => a + t * (b - a)) (b - a) 0
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (b-a)).const_add a)
    have hn : mix a b 0 ≠ 0 := by simpa [mix] using h
    have hf : major a b r K = (mix a b * fun x => Real.log (mix a b x) - Real.log r) := by
      funext t; simp [major, h, term]
    have hv : lin a b r + K * zeromass a b =
        (b-a) * (Real.log (mix a b 0) - Real.log r) + mix a b 0 * ((b-a) / mix a b 0) := by
      simp [lin, zeromass, h, mix]; field_simp
    rw [hf,hv]; exact hmix.mul ((hmix.log hn).sub_const (Real.log r))

private theorem term_le_major {a b r K t : ℝ} (hb : 0 ≤ b) (ht : 0 < t)
    (hlt : Real.log t ≤ K) : term (mix a b t) r ≤ major a b r K t := by
  by_cases h : a = 0
  · subst a
    by_cases h' : b = 0
    · simp [term, major, mix, h']
    · simp [mix, major, term, Real.log_mul ht.ne' h']; nlinarith [mul_nonneg (mul_nonneg ht.le hb) (sub_nonneg.mpr hlt)]
  · simp [major, h]

private theorem line_condition {ι : Type*} [Fintype ι] {a b r : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i)
    (hline : ∀ t : ℝ, 0 < t → t < 1 →
      ∑ i, term (a i) (r i) ≤ ∑ i, term (mix (a i) (b i) t) (r i)) (K : ℝ) :
    0 ≤ (∑ i, lin (a i) (b i) (r i)) + K * ∑ i, zeromass (a i) (b i) := by
  classical
  have hd := HasDerivAt.fun_sum (u := (univ : Finset ι))
      (fun i _ => major_deriv (a i) (b i) (r i) K)
  have h0 : ∀ i, major (a i) (b i) (r i) K 0 = term (a i) (r i) := by
    intro i; by_cases h : a i = 0 <;> simp [major, mix, h, term]
  rw [mul_sum, ← sum_add_distrib]
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, t < Real.exp K := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Real.exp_pos _))
  filter_upwards [self_mem_nhdsWithin, h1, he] with t ht ht1 hte
  have ht' : 0 < t := ht
  have hlog : Real.log t ≤ K := ((Real.log_lt_iff_lt_exp ht').mpr hte).le
  have hh := (hline t ht' ht1).trans (sum_le_sum fun i _ => term_le_major (a := a i) (r := r i) (hb i) ht' hlog)
  simp only [zero_add, h0, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht'.le) (sub_nonneg.mpr hh)

set_option linter.unusedVariables false in
theorem solution {ι : Type*} [Fintype ι] (C : ℝ) (hC : 0 ≤ C) (P : Set (ι → ℝ))
    (hPclosed : IsClosed P) (hPconv : Convex ℝ P)
    (hPsub : P ⊆ {p | ∑ i, p i = C ∧ ∀ i, 0 ≤ p i}) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (pstar : ι → ℝ) (hpstar : pstar ∈ P)
    (hmin : SinkhornHall.klDiv pstar r = ⨅ p ∈ P, SinkhornHall.klDiv p r) :
    ∀ p ∈ P,
      SinkhornHall.klDiv p pstar + SinkhornHall.klDiv pstar r ≤ SinkhornHall.klDiv p r := by
  classical
  intro p hp
  have ha := hPsub hpstar
  have hb := hPsub hp
  have hopt (z : ι → ℝ) (hz : z ∈ P) : klDiv pstar r ≤ klDiv z r := by
    rw [hmin]; exact (iInf_le _ z).trans (iInf_le _ hz)
  by_cases inf : ∃ i, r i = 0 ∧ 0 < p i
  · rw [show klDiv p r = ⊤ from by simp [klDiv, inf]]; exact le_top
  have hs (i) (h : r i = 0) : p i = 0 :=
    le_antisymm (le_of_not_gt fun hi => inf ⟨i,h,hi⟩) (hb.2 i)
  have hs' (i) (h : r i = 0) : pstar i = 0 := by
    by_contra hn
    have H : ∃ i, r i = 0 ∧ 0 < pstar i := ⟨i,h,lt_of_le_of_ne (ha.2 i) (Ne.symm hn)⟩
    have hh := hopt p hp
    rw [kl_finite hs, show klDiv pstar r = ⊤ from by simp [klDiv, H]] at hh
    exact EReal.coe_ne_top _ (top_unique hh)
  have hline (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
      ∑ i, term (pstar i) (r i) ≤ ∑ i, term (mix (pstar i) (p i) t) (r i) := by
    let z (i : ι) := mix (pstar i) (p i) t
    have hz : z ∈ P := by
      have heq : z = (1 - t) • pstar + t • p := by
        funext i; change mix _ _ _ = (1 - t) * _ + t * _; unfold mix; ring
      rw [heq]; exact hPconv hpstar hp (by linarith) ht.le (by ring)
    have hf (i) (hi : r i = 0) : z i = 0 := by simp [z, mix, hs i hi, hs' i hi]
    have hh := hopt z hz
    rw [kl_finite hs', kl_finite hf, EReal.coe_le_coe_iff] at hh
    exact hh
  let B := ∑ i, zeromass (pstar i) (p i)
  let S := ∑ i, lin (pstar i) (p i) (r i)
  have allK (K : ℝ) : 0 ≤ S + K * B := line_condition hb.2 hline K
  have hznon (i) : 0 ≤ zeromass (pstar i) (p i) := by unfold zeromass; split <;> simp [hb.2]
  have hB : B = 0 := by
    by_contra hn
    have hh := allK (-(S+1) / B)
    rw [div_mul_cancel₀ _ hn] at hh; linarith
  have hs'' (i) (hi : pstar i = 0) : p i = 0 := by
    have hh : zeromass (pstar i) (p i) ≤ B := single_le_sum (fun j _ => hznon j) (mem_univ i)
    rw [hB, zeromass, if_pos hi] at hh; exact le_antisymm hh (hb.2 i)
  have hS : 0 ≤ S := by simpa using allK 0
  have heq : S = (∑ i, term (p i) (r i)) - (∑ i, term (p i) (pstar i)) -
      (∑ i, term (pstar i) (r i)) + ((∑ i, p i) - ∑ i, pstar i) := by
    unfold S
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _; by_cases h : pstar i = 0
    · simp [term, lin, h, hs'' i h]
    · simp [term, lin, h]; ring
  rw [heq, hb.1, ha.1] at hS
  rw [kl_finite hs'', kl_finite hs', kl_finite hs, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

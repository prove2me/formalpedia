-- Prove2me | solution 1 for PriceQualityService.Oligopoly.priceRoot_spec
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T11:11:42.029696+00:00
-- url     : https://prove2.me/submissions/750f18b4-1f3e-4c30-9b98-5d859184ffae

import Mathlib
import Definitions.hex_b8.hex_b7.Def_PriceQualityService_Oligopoly_PriceRoot

namespace PriceRootSpecAux

open PriceQualityService.Oligopoly

theorem exists_root (k w A : ℝ) (hA : 0 < A) : ∃ p, IsPriceRoot k w A p := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set g : ℝ → ℝ := fun p => (p - k) * (1 - Real.exp (w - p) / A) with hg
  set p0 := max k (w - Real.log A) with hp0def
  set p1 := p0 + 2 + Real.log 2 with hp1def
  have hk0 : k ≤ p0 := le_max_left _ _
  have hw0 : w - Real.log A ≤ p0 := le_max_right _ _
  have hg0 : g p0 = 0 := by
    rcases le_total (w - Real.log A) k with hc | hc
    · have : p0 = k := max_eq_left hc
      simp [hg, this]
    · have hp0 : p0 = w - Real.log A := max_eq_right hc
      have : Real.exp (w - p0) = A := by rw [hp0, sub_sub_cancel, Real.exp_log hA]
      simp [hg, this, hA.ne']
  have hg1 : 1 ≤ g p1 := by
    have hk : 2 ≤ p1 - k := by linarith
    have he : Real.exp (w - p1) ≤ A / 2 := by
      have hle : w - p1 ≤ Real.log A - Real.log 2 := by linarith
      calc Real.exp (w - p1) ≤ Real.exp (Real.log A - Real.log 2) := Real.exp_le_exp.mpr hle
        _ = A / 2 := by rw [Real.exp_sub, Real.exp_log hA, Real.exp_log (by norm_num)]
    have hd : Real.exp (w - p1) / A ≤ 1 / 2 := by
      rw [div_le_iff₀ hA]; linarith
    show 1 ≤ (p1 - k) * (1 - Real.exp (w - p1) / A)
    nlinarith
  have hcont : ContinuousOn g (Set.Icc p0 p1) := by
    apply Continuous.continuousOn
    rw [hg]; fun_prop
  have hle : p0 ≤ p1 := by linarith
  obtain ⟨p, ⟨hp0, -⟩, hgp⟩ :=
    intermediate_value_Icc hle hcont ⟨by rw [hg0]; norm_num, hg1⟩
  have hne : p ≠ p0 := by
    rintro rfl; rw [hg0] at hgp; norm_num at hgp
  have hlt : p0 < p := lt_of_le_of_ne hp0 (Ne.symm hne)
  refine ⟨p, lt_of_le_of_lt hk0 hlt, ?_, hgp.symm⟩
  have hwl : w - p < Real.log A := by linarith
  calc Real.exp (w - p) < Real.exp (Real.log A) := Real.exp_lt_exp.mpr hwl
    _ = A := Real.exp_log hA

/-- On the admissible region the first-order expression is strictly increasing. -/
theorem lt_of_lt {k w A p p' : ℝ} (hA : 0 < A) (hp : IsPriceRoot k w A p)
    (hp' : IsPriceRoot k w A p') (hlt : p < p') :
    (p - k) * (1 - Real.exp (w - p) / A) < (p' - k) * (1 - Real.exp (w - p') / A) := by
  obtain ⟨hk, he, -⟩ := hp
  have hb : 0 < 1 - Real.exp (w - p) / A := by
    rw [sub_pos, div_lt_one hA]; exact he
  have hee : Real.exp (w - p') < Real.exp (w - p) := Real.exp_lt_exp.mpr (by linarith)
  have hbb : 1 - Real.exp (w - p) / A < 1 - Real.exp (w - p') / A := by
    have : Real.exp (w - p') / A < Real.exp (w - p) / A := div_lt_div_of_pos_right hee hA
    linarith
  have h1 : (p - k) * (1 - Real.exp (w - p) / A) < (p' - k) * (1 - Real.exp (w - p) / A) :=
    mul_lt_mul_of_pos_right (by linarith) hb
  have h2 : (p' - k) * (1 - Real.exp (w - p) / A) < (p' - k) * (1 - Real.exp (w - p') / A) :=
    mul_lt_mul_of_pos_left hbb (by linarith)
  linarith

theorem root_unique {k w A p p' : ℝ} (hA : 0 < A) (hp : IsPriceRoot k w A p)
    (hp' : IsPriceRoot k w A p') : p = p' := by
  rcases lt_trichotomy p p' with h | h | h
  · have := lt_of_lt hA hp hp' h
    rw [← hp.2.2, ← hp'.2.2] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := lt_of_lt hA hp' hp h
    rw [← hp.2.2, ← hp'.2.2] at this; exact absurd this (lt_irrefl _)

theorem spec1 (k w A : ℝ) (hA : 0 < A) :
    IsPriceRoot k w A (priceRoot k w A) ∧ ∀ p, IsPriceRoot k w A p → p = priceRoot k w A := by
  obtain ⟨p, hp⟩ := exists_root k w A hA
  have hS : {q : ℝ | IsPriceRoot k w A q} = {p} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨fun hq => root_unique hA hq hp, fun h => h ▸ hp⟩
  have hφ : priceRoot k w A = p := by
    show sInf {q : ℝ | IsPriceRoot k w A q} = p
    rw [hS, csInf_singleton]
  rw [hφ]
  exact ⟨hp, fun q hq => root_unique hA hq hp⟩

end PriceRootSpecAux

open PriceRootSpecAux PriceQualityService.Oligopoly in
theorem solution (k w : ℝ) :
    (∀ A : ℝ, 0 < A →
        IsPriceRoot k w A (priceRoot k w A) ∧ ∀ p, IsPriceRoot k w A p → p = priceRoot k w A) ∧
      StrictAntiOn (priceRoot k w) (Set.Ioi 0) ∧
      StrictAntiOn (fun A => Real.exp (w - priceRoot k w A) / A) (Set.Ioi 0) := by
  have hanti : StrictAntiOn (priceRoot k w) (Set.Ioi 0) := by
    intro A hA A' hA' hlt
    have hA0 : (0 : ℝ) < A := hA
    have hA0' : (0 : ℝ) < A' := hA'
    obtain ⟨⟨hk, he, heq⟩, -⟩ := spec1 k w A hA0
    obtain ⟨⟨hk', he', heq'⟩, -⟩ := spec1 k w A' hA0'
    by_contra hcon
    push_neg at hcon
    -- priceRoot A ≤ priceRoot A'
    set p := priceRoot k w A
    set p' := priceRoot k w A'
    have hb : 0 < 1 - Real.exp (w - p) / A := by
      rw [sub_pos, div_lt_one hA0]; exact he
    have hee : Real.exp (w - p') ≤ Real.exp (w - p) := Real.exp_le_exp.mpr (by linarith)
    have hd : Real.exp (w - p') / A' < Real.exp (w - p) / A := by
      calc Real.exp (w - p') / A' ≤ Real.exp (w - p) / A' := div_le_div_of_nonneg_right hee hA0'.le
        _ < Real.exp (w - p) / A := div_lt_div_of_pos_left (Real.exp_pos _) hA0 hlt
    have h1 : (p - k) * (1 - Real.exp (w - p) / A) < (p - k) * (1 - Real.exp (w - p') / A') :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    have h2 : (p - k) * (1 - Real.exp (w - p') / A') ≤ (p' - k) * (1 - Real.exp (w - p') / A') :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  refine ⟨fun A hA => spec1 k w A hA, hanti, ?_⟩
  intro A hA A' hA' hlt
  have hA0 : (0 : ℝ) < A := hA
  have hA0' : (0 : ℝ) < A' := hA'
  obtain ⟨⟨hk, -, heq⟩, -⟩ := spec1 k w A hA0
  obtain ⟨⟨hk', -, heq'⟩, -⟩ := spec1 k w A' hA0'
  have hφ := hanti hA hA' hlt
  -- e^{w-φ}/A = 1 - 1/(φ - k)
  have hrepr : ∀ {B : ℝ}, 0 < B → k < priceRoot k w B →
      1 = (priceRoot k w B - k) * (1 - Real.exp (w - priceRoot k w B) / B) →
      Real.exp (w - priceRoot k w B) / B = 1 - 1 / (priceRoot k w B - k) := by
    intro B hB hkB heqB
    have hpos : priceRoot k w B - k ≠ 0 := by linarith
    have h1 : 1 - Real.exp (w - priceRoot k w B) / B = 1 / (priceRoot k w B - k) := by
      rw [eq_div_iff hpos, mul_comm]; exact heqB.symm
    linarith
  show Real.exp (w - priceRoot k w A') / A' < Real.exp (w - priceRoot k w A) / A
  rw [hrepr hA0' hk' heq', hrepr hA0 hk heq]
  have hpos' : 0 < priceRoot k w A' - k := by linarith
  have : 1 / (priceRoot k w A - k) < 1 / (priceRoot k w A' - k) :=
    one_div_lt_one_div_of_lt hpos' (by linarith)
  linarith

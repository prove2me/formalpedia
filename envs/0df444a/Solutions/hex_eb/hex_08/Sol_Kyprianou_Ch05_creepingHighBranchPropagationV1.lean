-- Prove2me | solution 1 for Kyprianou.Ch05.creepingHighBranchPropagationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:06:25.247331+00:00
-- url     : https://prove2.me/submissions/92de4edd-45b3-4498-b562-46ab15530406

import Mathlib
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false
/-- Supremum of the high branch before a hypothetical low point is high by left upper semicontinuity. Near-origin high points and supermultiplicativity extend it, contradicting the supremum. -/
theorem solution
    (p : ℝ → ℝ) (x L H : ℝ) (hx : 0 < x)
    (hLH : L < H) (hHpos : 0 < H) (hHle : H ≤ 1)
    (hNonneg : ∀ t : ℝ, 0 < t → 0 ≤ p t)
    (hMul : ∀ a b : ℝ, 0 < a → 0 < b → p a * p b ≤ p (a+b))
    (hNear : ∀ δ : ℝ, 0 < δ → ∀ c : ℝ, c < 1 →
      ∃ h ∈ Ioo (0 : ℝ) δ, c < p h)
    (hLeft : ∀ s : ℝ, 0 < s → ∀ c : ℝ, p s < c →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (s-δ) s, p t < c)
    (hGap : ∀ t ∈ Ioc (0 : ℝ) x, p t ≤ L ∨ H ≤ p t) :
    ∀ y ∈ Ioc (0 : ℝ) x, H ≤ p y := by
  intro y hy
  by_contra! hybad
  let S : Set ℝ := {t | 0 < t ∧ t ≤ y ∧ H ≤ p t}
  obtain ⟨a,ha,hap⟩ := hNear y hy.1 L (hLH.trans_le hHle)
  have haGood := (hGap a ⟨ha.1,ha.2.le.trans hy.2⟩).resolve_left (not_le.mpr hap)
  have haS : a ∈ S := ⟨ha.1,ha.2.le,haGood⟩
  have hSne : S.Nonempty := ⟨a,haS⟩
  have hSb : BddAbove S := ⟨y,fun t ht => ht.2.1⟩
  let s := sSup S
  have hspos : 0 < s := ha.1.trans_le (le_csSup hSb haS)
  have hsy : s ≤ y := csSup_le hSne (fun t ht => ht.2.1)
  have hsGood : H ≤ p s := by
    by_contra! hsbad
    obtain ⟨δ,hδ,hloc⟩ := hLeft s hspos H hsbad
    obtain ⟨t,ht,htl⟩ := exists_lt_of_lt_csSup hSne
      (show s-δ < sSup S by change s-δ < s; linarith)
    have htles : t ≤ s := le_csSup hSb ht
    rcases lt_or_eq_of_le htles with htl' | he
    · exact (not_lt_of_ge ht.2.2) (hloc t ⟨htl,htl'⟩)
    · exact (not_lt_of_ge (he ▸ ht.2.2)) hsbad
  have hsy' : s < y := by
    rcases lt_or_eq_of_le hsy with h | h
    · exact h
    · exact False.elim ((not_lt_of_ge (h ▸ hsGood)) hybad)
  have hratio : L / H < 1 := (div_lt_iff₀ hHpos).mpr (by simpa using hLH)
  obtain ⟨h,hh,hph⟩ := hNear (y-s) (sub_pos.mpr hsy') (L/H) hratio
  have hnewpos : 0 < s+h := add_pos hspos hh.1
  have hnewle : s+h ≤ y := by linarith [hh.2]
  have hnew : L < p (s+h) := by
    calc
      L < H * p h := by simpa [mul_comm] using (div_lt_iff₀ hHpos).mp hph
      _ ≤ p s * p h := mul_le_mul_of_nonneg_right hsGood (hNonneg h hh.1)
      _ ≤ p (s+h) := hMul s h hspos hh.1
  have hnewGood := (hGap (s+h) ⟨hnewpos,hnewle.trans hy.2⟩).resolve_left (not_le.mpr hnew)
  have hnewS : s+h ∈ S := ⟨hnewpos,hnewle,hnewGood⟩
  have hcontr : s+h ≤ s := le_csSup hSb hnewS
  linarith [hh.1]


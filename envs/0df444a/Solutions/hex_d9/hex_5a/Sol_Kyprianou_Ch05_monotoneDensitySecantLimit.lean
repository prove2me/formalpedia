-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneDensitySecantLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:34:38.30796+00:00
-- url     : https://prove2.me/submissions/68ffd8e4-a1ac-4c9d-a67f-7f26605fcedf

import Mathlib
open Filter Set
set_option autoImplicit false

/-- The two nearby slopes of the power function have the same derivative limit. -/
theorem solution {I : Type} (l : Filter I) (g : I → Real)
    (A B : Real → I → Real) (rho : Real)
    (hA : ∀ a : Real, 0 < a → a < 1 →
      Tendsto (A a) l (nhds ((1-a^rho)/(1-a))))
    (hB : ∀ b : Real, 1 < b →
      Tendsto (B b) l (nhds ((b^rho-1)/(b-1))))
    (hb : ∀ a b : Real, 0 < a → a < 1 → 1 < b →
      ∀ᶠ i in l, min (A a i) (B b i) ≤ g i ∧ g i ≤ max (A a i) (B b i)) :
    Tendsto g l (nhds rho) := by
  have hd : HasDerivAt (fun x : Real => x^rho) rho 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := rho) (Or.inl (by norm_num))
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  rw [slope_fun_def_field] at hl hr
  simp only [Real.one_rpow] at hl hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε₂ : 0 < ε/2 := by positivity
  have hleft := Metric.tendsto_nhds.mp hl (ε/2) hε₂
  have hright := Metric.tendsto_nhds.mp hr (ε/2) hε₂
  have hpos : ∀ᶠ x : Real in nhdsWithin 1 (Iio 1), 0 < x :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (show ∀ᶠ x : Real in nhds 1, 0 < x from Ioi_mem_nhds (by norm_num))
  obtain ⟨a,ha,hap,ha1⟩ := (hleft.and (hpos.and self_mem_nhdsWithin)).exists
  obtain ⟨b,hb',hb1⟩ := (hright.and self_mem_nhdsWithin).exists
  have hsa : (a^rho-1)/(a-1) = (1-a^rho)/(1-a) := by
    rw [show a^rho-1 = -(1-a^rho) by ring, show a-1 = -(1-a) by ring, neg_div_neg_eq]
  rw [hsa] at ha
  have hAi := Metric.tendsto_nhds.mp (hA a hap ha1) (ε/2) hε₂
  have hBi := Metric.tendsto_nhds.mp (hB b hb1) (ε/2) hε₂
  filter_upwards [hAi,hBi,hb a b hap ha1 hb1] with i hiA hiB hi
  rw [Real.dist_eq, abs_lt] at ha hb' hiA hiB ⊢
  have hmin : rho-ε < min (A a i) (B b i) :=
    lt_min (by linarith [ha.1,hiA.1]) (by linarith [hb'.1,hiB.1])
  have hmax : max (A a i) (B b i) < rho+ε :=
    max_lt (by linarith [ha.2,hiA.2]) (by linarith [hb'.2,hiB.2])
  constructor
  · linarith [hmin.trans_le hi.1]
  · linarith [hi.2.trans_lt hmax]

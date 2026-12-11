-- Prove2me | Theorems.hex_31.hex_51.Thm_Loeffen2008_Bridges_compactVerificationOneStep
-- name    : Loeffen2008.Bridges.compactVerificationOneStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:48:12.402015+00:00
-- url     : https://prove2.me/theorems/31511c03-192e-5a57-84ab-d415dcd8bccc
-- title:
--   One-step bound for cutoff Lévy verification candidates
-- statement:
--   A nonnegative compact C2 test function lying below a verification candidate and agreeing locally on a reserve band inherits the candidate’s generator inequality there and the corresponding uniform small-time discounted transition bound.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Loeffen2008.Bridges.compactVerificationOneStep {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q a b A : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hab : a ≤ b) (hA : b ≤ A)
    (v f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hnonneg : ∀ t, 0 ≤ f t)
    (hf0 : ∀ t < 0, f t = 0) (hfA : ∀ t ≥ A, f t = 0)
    (hle : ∀ t, f t ≤ v t) (heq : ∀ t ∈ Icc a b, f =ᶠ[𝓝 t] v)
    (hHJB : ∀ t ∈ Icc a b, X.GeneratorIntegrable v t ∧ X.generator v t ≤ q*v t) :
    ∀ ε > (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), ∀ y ∈ Icc a b,
      Real.exp (-(q*h)) * (∫ ω, f (y+X.X h.toNNReal ω) ∂P) ≤ f y + h*ε := by sorry

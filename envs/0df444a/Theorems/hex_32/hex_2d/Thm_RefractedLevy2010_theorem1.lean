-- Prove2me | Theorems.hex_32.hex_2d.Thm_RefractedLevy2010_theorem1
-- name    : RefractedLevy2010.theorem1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T12:50:43.699578+00:00
-- url     : https://prove2.me/theorems/322dc5f5-851f-5b9c-8ac8-1d9c77006bbc
-- title:
--   Theorem 1: strong existence and pathwise uniqueness
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For every real initial reserve $x$ and threshold $b$, there exists an adapted jointly measurable process $U$ with càdlàg paths satisfying
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds
--   $$
--
--    for all $t\ge0$ simultaneously almost surely. Every other such solution is indistinguishable from $U$.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 26–27. Usual conditions permit a càdlàg modification on exceptional null sets. Spatial translation permits arbitrary real thresholds.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.theorem1
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) :
    ∃ U : ℝ≥0 → Ω → ℝ, IsSolution X δ b x U ∧
      ∀ V : ℝ≥0 → Ω → ℝ, IsSolution X δ b x V →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = V t ω := by sorry

-- Prove2me | Theorems.hex_39.hex_ab.Thm_GlobalTheory_T_dirichlet_series_exponential_sum_converges
-- name    : GlobalTheory.T.dirichlet_series_exponential_sum_converges
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:50:27.31753+00:00
-- url     : https://prove2.me/theorems/39ab4f74-64ab-5b91-93da-58429e58affc
-- title:
--   T: dirichlet series exponential sum converges
-- statement:
--   The T construction uses the dirichlet series exponential sum converges property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DirichletSeriesExponentialSumConvergesStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DirichletSeriesExponentialSumConvergesStatement.lean#L6-L10

import Mathlib
import Definitions.hex_53.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirichletSeriesExponentialSumConverges
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodEmptyIff
import Definitions.hex_dc.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DirichletSeriesExponentialSumConvergesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW Filter Topology Formalism.UG GlobalTheory.RSNonvan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dirichlet_series_exponential_sum_converges : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a b : ℕ) (σ : CG E a) (σ' : CG E b), σ.IsUnitary → σ'.IsUnitary → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), UnrOutside T σ → UnrOutside T σ' → ∀ x : ℝ, 1 < x → ∃ g : ℂ, HasSum (fun p : {w : HeightOneSpectrum (𝓞 E) // w ∉ T} × ℕ => ((dcoef σ σ' p.1.1 p.2 : ℝ) : ℂ) * Complex.exp (-((dexp p.1.1 p.2 : ℝ) : ℂ) * (x : ℂ))) g ∧ (∏' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, lfac σ σ (x : ℂ) w.1) * (∏' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, lfac σ' σ' (x : ℂ) w.1) * (∏' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, lfac σ σ' (x : ℂ) w.1) * (∏' w : {w : HeightOneSpectrum (𝓞 E) // w ∉ T}, lfac σ' σ (x : ℂ) w.1) = Complex.exp g := by sorry

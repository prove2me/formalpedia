-- Prove2me | Theorems.hex_0d.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_Deg_det_ne_zero_of_local_inverse
-- name    : GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg.det_ne_zero_of_local_inverse
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:30:14.397455+00:00
-- url     : https://prove2.me/theorems/0dbc7a4e-2988-51e2-b944-a62fc9111673
-- title:
--   Deg: det ne zero of local inverse
-- statement:
--   The Deg construction uses the det ne zero of local inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionCompatiblePullback.lean#L67-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionCompatiblePullback.lean#L67-L178

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_f1.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicDegreeOneBiholomorphism
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_29.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_cc.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg.det_ne_zero_of_local_inverse {P J : Ideal (MRing ι)} {P' J' : Ideal (MRing ι')} {D : ℕ}
    {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} (R : AnLogRes P J D) (R' : AnLogRes P' J' D)
    {π : R.X → X} {ρ : X → R.X} {h : R'.X → X}
    {Rel : ((Σ k, ι' k) → ℂ) → ((Σ k, ι k) → ℂ) → Prop}
    (hρ : HoloMap A R.A ρ) (hπρ : ∀ s, π (ρ s) = s) (hh : HoloMap R'.A A h)
    (hRelO : ∀ z z₁ w w₁, Rel z w → SameOrbit z₁ z → SameOrbit w₁ w → Rel z₁ w₁)
    (hgr : ∀ x x₀, π x₀ = h x → Rel (R'.lift x x) (R.lift x₀ x₀))
    (j : Fin R'.A.n) (c : Fin A.n) (t : Fin D → ℂ) (ht : t ∈ (R'.A.chart j).target)
    (hc : h ((R'.A.chart j).symm t) ∈ (A.chart c).source)
    (hzJ : R'.lift ((R'.A.chart j).symm t) ((R'.A.chart j).symm t) ∉ mcPts J')
    {V : Set ((Σ k, ι k) → ℂ)} {V' : Set ((Σ k, ι' k) → ℂ)} {f : ((Σ k, ι k) → ℂ) → (Σ k, ι' k) → ℂ}
    (hV : IsOpen V)
    (hwV : R.lift (ρ (h ((R'.A.chart j).symm t))) (ρ (h ((R'.A.chart j).symm t))) ∈ V)
    (hV' : IsOpen V') (hzV : R'.lift ((R'.A.chart j).symm t) ((R'.A.chart j).symm t) ∈ V')
    (hf : AnalyticOnNhd ℂ f V)
    (hrel : ∀ z'' ∈ V' ∩ mcPts P', ∀ w ∈ V ∩ mcPts P, Rel z'' w → SameOrbit (f w) z'') :
    LinearMap.det (fderiv ℂ (A.chart c ∘ h ∘ (R'.A.chart j).symm) t :
      (Fin D → ℂ) →ₗ[ℂ] (Fin D → ℂ)) ≠ 0 := by sorry

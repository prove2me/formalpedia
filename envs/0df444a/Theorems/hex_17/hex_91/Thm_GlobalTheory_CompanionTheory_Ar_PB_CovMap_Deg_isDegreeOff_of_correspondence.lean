-- Prove2me | Theorems.hex_17.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_Deg_isDegreeOff_of_correspondence
-- name    : GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg.isDegreeOff_of_correspondence
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:30:21.808217+00:00
-- url     : https://prove2.me/theorems/1791f0cb-1218-54ed-aa87-8c35dbdaa8d8
-- title:
--   Deg: is Degree Off of correspondence
-- statement:
--   The Deg construction uses the is Degree Off of correspondence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionCompatiblePullback.lean#L180-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogResolutionCompatiblePullback.lean#L180-L264

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_f1.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicDegreeOneBiholomorphism
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_29.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullback
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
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

theorem GlobalTheory.CompanionTheory.Ar.PB.CovMap.Deg.isDegreeOff_of_correspondence : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (P J : Ideal (MRing ι)) (P' J' : Ideal (MRing ι')) (D : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas D X) (R : AnLogRes P J D) (π : R.X → X) (R' : AnLogRes P' J' D) (h : R'.X → X) (Rel : ((Σ k, ι' k) → ℂ) → ((Σ k, ι k) → ℂ) → Prop) (G : MRing ι) (G₂ : MRing ι') (aG : K → ℕ) (aG₂ : K' → ℕ) (e : ℕ), J = ⊤ → IsArithVar P (D + 1) → IsArithVar P' (D + 1) → HoloMap R.A A π → IsDegreeOff A R.A π 1 ∅ → HoloMap R'.A A h → IsMultiHomog G aG → G ∉ P → IsMultiHomog G₂ aG₂ → G₂ ∉ P' → (∀ z z₁ w w₁, Rel z w → SameOrbit z₁ z → SameOrbit w₁ w → Rel z₁ w₁) → (∀ x x₀, π x₀ = h x → Rel (R'.lift x x) (R.lift x₀ x₀)) → (∀ x x₀, Rel (R'.lift x x) (R.lift x₀ x₀) → π x₀ = h x) → (∀ w ∈ mcPts P, eval w (map (Int.castRingHom ℂ) G) ≠ 0 → {O | ∃ z ∈ mcPts P', O = {z'' | SameOrbit z'' z} ∧ Rel z w}.ncard = e) → (∀ z ∈ mcPts P', z ∈ mcPts J' → ∀ w ∈ mcPts P, Rel z w → eval w (map (Int.castRingHom ℂ) G) = 0) → (∀ z ∈ mcPts P', ∀ w ∈ mcPts P, Rel z w → eval w (map (Int.castRingHom ℂ) G) = 0 → eval z (map (Int.castRingHom ℂ) G₂) = 0) → (∀ z ∈ mcPts P', ∀ w₀ ∈ mcPts P, Rel z w₀ → eval w₀ (map (Int.castRingHom ℂ) G) ≠ 0 → ∃ (V : Set ((Σ k, ι k) → ℂ)) (V' : Set ((Σ k, ι' k) → ℂ)) (f : ((Σ k, ι k) → ℂ) → (Σ k, ι' k) → ℂ), IsOpen V ∧ w₀ ∈ V ∧ IsOpen V' ∧ z ∈ V' ∧ AnalyticOnNhd ℂ f V ∧ ∀ z'' ∈ V' ∩ mcPts P', ∀ w ∈ V ∩ mcPts P, Rel z'' w → SameOrbit (f w) z'') → IsDegreeOff A R'.A h e (π '' {x | eval (R.lift x x) (map (Int.castRingHom ℂ) G) = 0}) := by sorry

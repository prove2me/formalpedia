-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ProvConj.exists_not_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:47:30.091155+00:00
-- url     : https://prove2.me/submissions/c93a2b6b-a988-4501-9a80-26f399b48a31

import Mathlib
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_e7.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PCutoffs
import Definitions.hex_2a.hex_f9.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ContinuousTmaxShift
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_99.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_JointExample
import Definitions.hex_f3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphPoints
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_e8.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHolds
import Definitions.hex_30.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceRateStatementHolds
import Definitions.hex_8e.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SignedConvergenceStatementHolds
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_9d.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularFamilyC2PullbackOfSection
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_81.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HsLinksOfMoriwaki
import Definitions.hex_4a.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwaki
import Definitions.hex_a0.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwakiFibreNormPullback
import Definitions.hex_58.hex_af.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsRingHomComplex
import Theorems.hex_a5.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_ProvConj_exists_two
import Theorems.hex_04.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_ProvConj_conj_mem
import Theorems.hex_8a.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_ProvConj_MUc_h
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_20.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_PointwiseLelong_exists_max_c79fae73757f
import Theorems.hex_fb.hex_32.Thm_P2M_GroundTheory_Heights__Heights_Regular_le_tmax_639e995f5930
import Theorems.hex_b8.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Regular_tmax_le_5df8adbdca5e
import Theorems.hex_2a.hex_5d.Thm_ReciprocityTheory_AnForm_A_le_tmax
import Theorems.hex_cc.hex_c5.Thm_ReciprocityTheory_AnForm_A_tmax_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ProvConj
open MeasureTheory _root_.Metric Filter Topology
open ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.Regular hiding le_tmax tmax_le
open GroundTheory.Heights₂.Heights.LowerBoundFree ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
namespace GlobalTheory.CompanionTheory.Ar.ProvConj
theorem _root_.solution (X : ComponentSetting D O Lt) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal D.y))
    (hne : X.M.proj z ≠ X.M.proj (conjVec z))
    (hv : ∀ p ∈ D.S, ∀ z ∈ mcPts (mCoordIdeal D.y), 0 < D.vertFactor p z) :
    ∃ (S' : BoundedRegularisationSetting X.M D.Xo X.H.aMu (cuspCorr X.H X.Cd)) (hS' : S'.IsTied),
      ¬ MUConjInvariant { X with S' := S', S'_tied := hS' } := by
  by_contra hall
  push Not at hall
  have hev : ∀ (S' : BoundedRegularisationSetting X.M D.Xo X.H.aMu (cuspCorr X.H X.Cd)), S'.IsTied →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), (MUc X.H S' (4 * D.f + 2) 1 1 t).h (conjVec z) = (MUc X.H S' (4 * D.f + 2) 1 1 t).h z := by
    intro S' hS'
    obtain ⟨t₀, ht₀, h⟩ := hall S' hS' (4 * D.f + 2) 1 1 le_rfl le_rfl le_rfl
    filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
    exact h t ht.1 ht.2 z
  have key := fun j : {j // X.M.proj z ∈ X.S'.B.mid j} => exists_two X.S' X.S'_tied hne j.1 j.2
  choose S₁ S₂ h₁ h₂ r₁ r₂ hw using key
  have e₁ := eventually_all.2 fun j => hev (S₁ j) (h₁ j)
  have e₂ := eventually_all.2 fun j => hev (S₂ j) (h₂ j)
  obtain ⟨t, ⟨a₁, a₂⟩, ht⟩ := ((e₁.and e₂).and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht
  obtain ⟨j, hj⟩ := Finite.exists_max fun j : {j // X.M.proj z ∈ X.S'.B.mid j} =>
    X.S'.B.phReg X.S'.ρ t j (X.M.proj z)
  obtain ⟨c, hc, hcz⟩ := MUc_h (H := X.H) (M := X.M) (w := cuspCorr X.H X.Cd) hz hv X.S'.ref (4 * D.f + 2)
  obtain ⟨c', -, hcz'⟩ := MUc_h (H := X.H) (M := X.M) (w := cuspCorr X.H X.Cd) (conj_mem hz) hv X.S'.ref (4 * D.f + 2)
  have b₁ := a₁ j
  have b₂ := a₂ j
  rw [hcz _ _ (r₁ j), hcz' _ _ (r₁ j)] at b₁
  rw [hcz _ _ (r₂ j), hcz' _ _ (r₂ j), ← (hw j t ht).1, b₁] at b₂
  have := Real.exp_injective (mul_left_cancel₀ hc.ne' b₂)
  have hlt := (hw j t ht).2 fun k hk => hj ⟨k, hk⟩
  linarith
end GlobalTheory.CompanionTheory.Ar.ProvConj

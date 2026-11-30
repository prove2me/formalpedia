-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.MuLimit.rel_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:48:51.502953+00:00
-- url     : https://prove2.me/submissions/32e3d1e0-afd1-46d8-af95-90ea2e487ee2

import Mathlib
import Definitions.hex_29.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuMeasureLimit
import Definitions.hex_99.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuMeasureLimit
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_cf.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisorStatement
import Definitions.hex_47.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsMeasurableDominatingFunctionStatement
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_5f.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2Statement
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MeasureLimitStatementHolds
import Theorems.hex_dc.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MuLimit_holo_mono
import Theorems.hex_b6.hex_f1.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MuLimit_mem_Xo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.MuLimit
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo
  GroundTheory.Heights₂.Heights.LowerBoundFree
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
namespace GlobalTheory.CompanionTheory.Ar.Giv.MuLimit
theorem _root_.solution (X : ComponentSetting D O Lt) (x y₀ : X.M.Xc) (hop : IsOpen X.S.R.Yo)
    (hy : y₀ ∈ (X.S.R.th + LocPot.ofFun X.S.R.ph).U x ∩ X.S.R.Yo) :
    ∃ U : Set X.M.Xc, IsOpen U ∧ y₀ ∈ U ∧ U ⊆ (X.S.R.th + LocPot.ofFun X.S.R.ph).U x ∩ X.S.R.Yo ∧
      ∃ s : X.M.Xc → (Σ k, ι k) → ℂ, (∀ y' ∈ U, s y' ∈ mcPts (mCoordIdeal D.y) ∧ X.M.proj (s y') = y') ∧
        (∀ p, X.M.atlas.HoloOn U fun y' => s y' p) ∧ ∃ G : X.M.Xc → ℂ, X.M.atlas.HoloOn U G ∧
          ∀ y' ∈ U, (X.S.R.th + LocPot.ofFun X.S.R.ph).φ x y' -
            (fun z => (1 : ℝ) * Real.log ((muLine X.H).h z)) (s y') = (G y').re := by
  obtain ⟨U₀, hU₀, hy₀, hsub, s, hs, hh, G₀, hG₀, e₀⟩ := X.S.th_ref x y₀ hy.1.1
  refine ⟨U₀ ∩ X.S.R.Yo, hU₀.inter hop, ⟨hy₀, hy.2⟩, fun y hy' => ⟨⟨hsub hy'.1, Set.mem_univ _⟩, hy'.2⟩,
    s, fun y hy' => hs y hy'.1, fun p => holo_mono (hh p) fun y hy' => hy'.1, G₀,
    holo_mono hG₀ fun y hy' => hy'.1, ?_⟩
  intro y hy'
  have hm := (hs y hy'.1).1
  have hp := (hs y hy'.1).2
  have hYs : X.M.proj (s y) ∈ X.S.R.Yo := by rw [hp]; exact hy'.2
  have h1 := e₀ y hy'.1
  have h2 := X.S.ph_eq (s y) ⟨mem_Xo X hm hYs, hm⟩ hYs
  rw [hp] at h2
  show X.S.R.th.φ x y + X.S.R.ph y - 1 * Real.log ((muLine X.H).h (s y)) = _
  rw [h2, ← h1]
  ring
end GlobalTheory.CompanionTheory.Ar.Giv.MuLimit

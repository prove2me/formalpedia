-- Prove2me | Theorems.hex_05.hex_a5.Thm_LevelTowerAlt_analyticAt_proj_gen
-- name    : LevelTowerAlt.analyticAt_proj_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:33:13.55954+00:00
-- url     : https://prove2.me/theorems/05a56ea8-381f-562a-a395-4c397c09acf0
-- title:
--   Level Tower Alt: analytic At proj gen
-- statement:
--   The Level Tower Alt construction uses the analytic At proj gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ContDiffAtSmoothOnProj.lean#L124-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ContDiffAtSmoothOnProj.lean#L124-L153

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Theorems.hex_2f.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Regular_analyticAt_comp_symm_of_holoOn_7994d19dece0
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
open scoped ContDiff
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open GroundTheory.Heights₂.Heights.Regular (analyticAt_comp_symm_of_holoOn contDiffAt_comp_symm_of_smoothOn)
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W) (M : XModel D)

theorem LevelTowerAlt.analyticAt_proj_gen {P : Ideal (MRing J)} {n : ℕ} (hP : IsMultiHomogIdeal P) (M : CxModel P n)
    {Bd : Set ((Σ k, J k) → ℂ)} (χ : SncChart P n Bd) {e : OpenPartialHomeomorph M.Xc (Fin n → ℂ)}
    (he : IsCompatChart M.atlas e) {t : Fin n → ℂ} (ht : t ∈ ball (0 : Fin n → ℂ) 1)
    (hT : ∃ (V : Set ((Σ k, J k) → ℂ)) (T : ((Σ k, J k) → ℂ) → Fin n → ℂ), IsOpen V ∧ χ.γ t ∈ V ∧
      AnalyticOnNhd ℂ T V ∧ T (χ.γ t) = t ∧ ∀ z ∈ V ∩ mcPts P, T z ∈ Metric.ball 0 1 ∧
        ∃ c : K → ℂ, (∀ k, c k ≠ 0) ∧ z = torusSmul c (χ.γ (T z)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → (Σ k, J k) → ℂ} {u : E} (hg : AnalyticAt ℂ g u)
    (hm : ∀ᶠ v in 𝓝 u, g v ∈ mcPts P) (hsrc : M.proj (g u) ∈ e.source)
    {c : K → ℂ} (hc : ∀ k, c k ≠ 0) (hgu : g u = torusSmul c (χ.γ t)) :
    AnalyticAt ℂ (fun v => e (M.proj (g v))) u := by sorry

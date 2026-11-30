-- Prove2me | Theorems.hex_3a.hex_55.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MUcLeviChart_bregRef_disc_55368f1c9664
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_MUcLeviChart_bregRef_disc_55368f1c9664
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:48:02.082523+00:00
-- url     : https://prove2.me/theorems/3a5554a9-36c5-5c4e-af93-542cd0a33dcb
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements MUc Levi Chart breg Ref disc 55368f1c9664: P2 M Ground Theory Heights  Heights Nine Statements MUc Levi Chart breg Ref disc 55368f1c9664
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements MUc Levi Chart breg Ref disc 55368f1c9664 construction uses the P2 M Ground Theory Heights  Heights Nine Statements MUc Levi Chart breg Ref disc 55368f1c9664 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PMUcLeviChart.lean#L22-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PMUcLeviChart.lean#L22-L83

import Mathlib
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_b0.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRefChartDisc
import Definitions.hex_8a.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcSmooth
import Definitions.hex_0a.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StMUcLeviChart
import Definitions.hex_dc.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcLeviChart
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm (levi levi_comp levi_add_smul levi_re_analytic levi_congr)
open ReciprocityTheory.AnForm.M (IsCompatChart)
open GroundTheory.Heights₂.Heights.NineStatements.MUcLeviChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_MUcLeviChart_bregRef_disc_55368f1c9664 (hProj : ProjChartHolo.Statement) (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D)
    (M : XModel D) {w : ((Σ k, ι k) → ℂ) → ℝ} (S : BoundedRegularisationSetting M D.Xo H.aMu w) (j : Fin S.B.N)
    (γ : ℂ → (Σ k, ι k) → ℂ) (hγ : AnalyticAt ℂ γ 0) (hmem : ∀ᶠ s in 𝓝 (0 : ℂ), γ s ∈ mcPts (mCoordIdeal D.y))
    (hsrc : M.proj (γ 0) ∈ (S.B.chart j).source) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
      Real.log (S.ref.h (γ s)) = S.B.q j (S.B.chart j (M.proj (γ s))) - (G s).re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«MUcLeviChart».«bregRef_disc» := P2M_GroundTheory_Heights__Heights_NineStatements_MUcLeviChart_bregRef_disc_55368f1c9664

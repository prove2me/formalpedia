-- Prove2me | Theorems.hex_13.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_MUcLeviChart_MUc_h_eq_482944ff9a5a
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_MUcLeviChart_MUc_h_eq_482944ff9a5a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:47:56.627844+00:00
-- url     : https://prove2.me/theorems/134ad4a9-478c-519b-8a7d-f35862460834
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements MUc Levi Chart MUc h eq 482944ff9a5a: P2 M Ground Theory Heights  Heights Nine Statements MUc Levi Chart MUc h eq 482944ff9a5a
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements MUc Levi Chart MUc h eq 482944ff9a5a construction uses the P2 M Ground Theory Heights  Heights Nine Statements MUc Levi Chart MUc h eq 482944ff9a5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PMUcLeviChart.lean#L87-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PMUcLeviChart.lean#L87-L134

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
open MuRegSmooth TopNPoly NbarSmooth

theorem P2M_GroundTheory_Heights__Heights_NineStatements_MUcLeviChart_MUc_h_eq_482944ff9a5a (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D) (M : XModel D)
    {w : ((Σ k, ι k) → ℂ) → ℝ} (S : BoundedRegularisationSetting M D.Xo H.aMu w) (B p q : ℕ) (t : ℝ) :
    ∀ z ∈ mcPts (mCoordIdeal D.y), (MUc H S B p q t).h z = (S.ref.h z * Real.exp (S.bregWeight t (M.proj z))) ^ q *
        (∏ p' ∈ D.SB B, D.vertFactor p' z) ^ q * D.A'.h z ^ p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«MUcLeviChart».«MUc_h_eq» := P2M_GroundTheory_Heights__Heights_NineStatements_MUcLeviChart_MUc_h_eq_482944ff9a5a

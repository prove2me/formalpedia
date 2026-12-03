-- Prove2me | Theorems.hex_05.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_BuildK_exists_bdry_form
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.BuildK.exists_bdry_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:03:06.188844+00:00
-- url     : https://prove2.me/theorems/05465cbc-e866-5575-bde2-fa762163d3c7
-- title:
--   Build K: exists bdry form
-- statement:
--   The Build K construction uses the exists bdry form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/CmpBuild.lean#L115-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/CmpBuild.lean#L115-L121

import Mathlib
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_b9.hex_67.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockExtensionArithVar
import Definitions.hex_8e.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineIsomorphismGroupoidLawsStatement
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LineIsomorphismDefectFunctionStatement
import Definitions.hex_fd.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompatStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_e8.hex_ec.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RCombine
import Definitions.hex_15.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCoversComplexPointsStatement
import Definitions.hex_14.hex_58.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_DenseNonvan
import Definitions.hex_02.hex_08.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CmpBuild
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.BuildK
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]

theorem GlobalTheory.CompanionTheory.Ar.Cmp.BuildK.exists_bdry_form {P₁ : Ideal (MRing ι₁)} {D : ℕ} {σ : Type} {S : AnSys D σ} (Re : Realis S P₁)
    (h : AlgOver Re) : ∃ (γ : MRing ι₁) (c : K₁ → ℕ), IsMultiHomog γ c ∧ γ ∉ P₁ ∧
      ∀ x, Re.π x ∈ bdry S.s → evC (Re.R.lift x x) γ = 0 := by sorry

-- Prove2me | Theorems.hex_44.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_flagInt_word_cast
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.flagInt_word_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:59:05.400405+00:00
-- url     : https://prove2.me/theorems/446ba4b1-7b76-57b0-9930-09e9ec758292
-- title:
--   Giv: flag Int word cast
-- statement:
--   The Giv construction uses the flag Int word cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagPointsIntegralProductFormula.lean#L90-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagPointsIntegralProductFormula.lean#L90-L97

import Mathlib
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_ea.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotLtLtOfMemMinimalPrimes
import Definitions.hex_4a.hex_08.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreePolynomialEvalStatement
import Definitions.hex_eb.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointsIntegralProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Giv.flagInt_word_cast {n : ℕ} (w : Fin n → Ψ × Fin N) :
    ((flagInt Ψ N (∏ r, X (w r)) : ℚ) : ℝ) =
      ∑ u : Ψ → Equiv.Perm (Fin N), (∏ τ, ((Equiv.Perm.sign (u τ) : ℤ) : ℝ)) *
        (∏ r, X (w r) : Top.RP Ψ N).coeff (Top.permExp u) := by sorry

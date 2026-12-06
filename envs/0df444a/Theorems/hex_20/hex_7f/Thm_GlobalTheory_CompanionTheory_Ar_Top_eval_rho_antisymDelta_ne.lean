-- Prove2me | Theorems.hex_20.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Top_eval_rho_antisymDelta_ne
-- name    : GlobalTheory.CompanionTheory.Ar.Top.eval_rho_antisymDelta_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:44:57.853333+00:00
-- url     : https://prove2.me/theorems/207f9472-dd75-5f69-b8b3-7b7fea1d7927
-- title:
--   Top: eval rho antisym Delta ne
-- statement:
--   The Top construction uses the eval rho antisym Delta ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/EvalRhoAntisymDeltaNe.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/EvalRhoAntisymDeltaNe.lean#L52-L62

import Mathlib
import Definitions.hex_59.hex_f7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_AgreementPos
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_88.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProportionalStatement
import Definitions.hex_e3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerArithAgreementStatement
import Definitions.hex_67.hex_38.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreementStatement
import Definitions.hex_4a.hex_08.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreePolynomialEvalStatement
import Definitions.hex_da.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPolynomialEvalStatement
import Definitions.hex_54.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_EvalRhoAntisymDeltaNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.eval_rho_antisymDelta_ne {Ψ : Type} [Fintype Ψ] {N : ℕ} :
    eval (fun x : Ψ × Fin N => (rhoWt : Wt Ψ N) x.1 x.2) (GroundTheory.Heights₂.Heights.antisymDelta Ψ N) ≠ 0 := by sorry

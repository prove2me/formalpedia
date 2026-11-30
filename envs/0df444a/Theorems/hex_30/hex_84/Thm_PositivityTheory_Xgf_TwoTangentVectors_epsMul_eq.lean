-- Prove2me | Theorems.hex_30.hex_84.Thm_PositivityTheory_Xgf_TwoTangentVectors_epsMul_eq
-- name    : PositivityTheory.Xgf.TwoTangentVectors.epsMul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:30:54.33683+00:00
-- url     : https://prove2.me/theorems/3084b37f-0056-510a-b049-9023fbceb776
-- title:
--   Two Tangent Vectors: eps Mul eq
-- statement:
--   The Two Tangent Vectors construction uses the eps Mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GDerivLin.lean#L66-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GDerivLin.lean#L66-L66

import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
import Definitions.hex_d0.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartX
import Definitions.hex_0a.hex_2a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GDerivLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.TwoTangentVectors
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)

theorem PositivityTheory.Xgf.TwoTangentVectors.epsMul_eq (c : ℂ) : ReciprocityTheory.ChartRestriction.G.Geo.Tor.epsMul c = GlobalTheory.CompanionTheory.Ar.epsMul c := by sorry

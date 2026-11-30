-- Prove2me | Theorems.hex_01.hex_b5.Thm_PositivityTheory_Xgf_sesq_sum_smul_right
-- name    : PositivityTheory.Xgf.sesq_sum_smul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:16:45.185903+00:00
-- url     : https://prove2.me/theorems/01b5f44d-df48-50f1-9533-92f756f88771
-- title:
--   Xgf: sesq sum smul right
-- statement:
--   The Xgf construction uses the sesq sum smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DTrans.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DTrans.lean#L32-L38

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_28.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SesqSesquilinearSkewHermitianStatement
import Definitions.hex_6c.hex_72.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsNsmulMemSpanFullFamily
import Definitions.hex_e0.hex_b4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DTrans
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
open PositivityTheory PositivityTheory.Xgf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H)

theorem PositivityTheory.Xgf.sesq_sum_smul_right {I : Type} [Fintype I] (c : I → 𝓞 E) (e : I → D.La) (x : D.La) :
    sesq D x (∑ i, c i • e i) = ∑ i, IsCMField.complexConj E (c i : E) * sesq D x (e i) := by sorry

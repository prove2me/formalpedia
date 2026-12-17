-- Prove2me | Theorems.hex_25.hex_2f.Thm_GlobalTheory_BaseKaehler_pair_eq_iff
-- name    : GlobalTheory.BaseKaehler.pair_eq_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:55:29.50152+00:00
-- url     : https://prove2.me/theorems/252fe3a8-a2a5-5099-9ff8-054c14a12bc5
-- title:
--   Base Kaehler: pair eq iff
-- statement:
--   The Base Kaehler construction uses the pair eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPositiveArithmeticKaehlerForm.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPositiveArithmeticKaehlerForm.lean#L25-L34

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_62.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernRealClosedStatement
import Definitions.hex_27.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPullback
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_d5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyHessianPosDefOfChartStatement
import Definitions.hex_d8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionChartInjectiveDerivativeStatement
import Definitions.hex_fc.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormConjSwapStatement
import Definitions.hex_b2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveArithmeticKaehlerForm
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas relCot dRel IsRelAcyclic)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
set_option autoImplicit false
open GlobalTheory GlobalTheory.BaseKaehler
open GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernTop GlobalTheory.Points
open scoped ComplexConjugate

theorem GlobalTheory.BaseKaehler.pair_eq_iff {n : ℕ} (a b a' b' : Fin n) :
    ({a'.castAdd n, b'.natAdd n} : Finset (Fin (n + n))) = {a.castAdd n, b.natAdd n} ↔ a' = a ∧ b' = b := by sorry

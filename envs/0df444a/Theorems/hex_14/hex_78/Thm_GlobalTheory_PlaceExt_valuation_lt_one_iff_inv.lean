-- Prove2me | Theorems.hex_14.hex_78.Thm_GlobalTheory_PlaceExt_valuation_lt_one_iff_inv
-- name    : GlobalTheory.PlaceExt.valuation_lt_one_iff_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:25:01.044022+00:00
-- url     : https://prove2.me/theorems/14788411-707d-5768-b13f-5c60ae12a08c
-- title:
--   Place Ext: valuation lt one iff inv
-- statement:
--   The Place Ext construction uses the valuation lt one iff inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsValuationExtensionField.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsValuationExtensionField.lean#L10-L16

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_f1.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationExtensionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
open GlobalTheory GlobalTheory.PlaceExt

theorem GlobalTheory.PlaceExt.valuation_lt_one_iff_inv {L : Type*} [Field L] (V : ValuationSubring L) (y : L) :
    V.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ V := by sorry

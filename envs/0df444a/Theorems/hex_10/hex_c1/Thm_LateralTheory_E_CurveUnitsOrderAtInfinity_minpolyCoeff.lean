-- Prove2me | Theorems.hex_10.hex_c1.Thm_LateralTheory_E_CurveUnitsOrderAtInfinity_minpolyCoeff
-- name    : LateralTheory.E.CurveUnitsOrderAtInfinity.minpolyCoeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:53:59.271236+00:00
-- url     : https://prove2.me/theorems/10c1df3a-01b7-5bf2-a6f5-63a24cf06a04
-- title:
--   Curve Units Order At Infinity: minpoly Coeff
-- statement:
--   The Curve Units Order At Infinity construction uses the minpoly Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveUnitsOrderAtInfinity.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveUnitsOrderAtInfinity.lean#L10-L16

import Definitions.hex_f8.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfD
import Definitions.hex_ff.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfF
import Definitions.hex_2d.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafFinInfPf
import Definitions.hex_93.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafFinValPf
import Definitions.hex_de.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CurveUnitsOrderAtInfinity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IntermediateField.algebraAdjoinAdjoin
open LateralTheory LateralTheory.E LateralTheory.E.CurveUnitsOrderAtInfinity

theorem LateralTheory.E.CurveUnitsOrderAtInfinity.minpolyCoeff : LateralTheory.E.E4.LeafMinpolyCoeff := by sorry

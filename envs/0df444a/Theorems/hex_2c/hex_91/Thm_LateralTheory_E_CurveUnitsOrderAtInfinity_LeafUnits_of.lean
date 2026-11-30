-- Prove2me | Theorems.hex_2c.hex_91.Thm_LateralTheory_E_CurveUnitsOrderAtInfinity_LeafUnits_of
-- name    : LateralTheory.E.CurveUnitsOrderAtInfinity.LeafUnits_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:54:17.655459+00:00
-- url     : https://prove2.me/theorems/2c91eaab-e58e-5d97-a7a0-d0702ed64e37
-- title:
--   Curve Units Order At Infinity: Leaf Units of
-- statement:
--   The Curve Units Order At Infinity construction uses the Leaf Units of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveUnitsOrderAtInfinity.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveUnitsOrderAtInfinity.lean#L21-L23

import Definitions.hex_f8.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfD
import Definitions.hex_ff.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfF
import Definitions.hex_2d.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafFinInfPf
import Definitions.hex_93.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafFinValPf
import Definitions.hex_de.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CurveUnitsOrderAtInfinity
import Theorems.hex_78.hex_21.Thm_LateralTheory_E_E4_LeafUnits_of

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

theorem LateralTheory.E.CurveUnitsOrderAtInfinity.LeafUnits_of : LateralTheory.E.E4.LeafUnits := by sorry

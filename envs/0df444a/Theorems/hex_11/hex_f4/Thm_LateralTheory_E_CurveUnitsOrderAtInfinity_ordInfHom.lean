-- Prove2me | Theorems.hex_11.hex_f4.Thm_LateralTheory_E_CurveUnitsOrderAtInfinity_ordInfHom
-- name    : LateralTheory.E.CurveUnitsOrderAtInfinity.ordInfHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:54:03.627495+00:00
-- url     : https://prove2.me/theorems/11f44471-ddae-52aa-8973-7d427466ed4c
-- title:
--   Curve Units Order At Infinity: ord Inf Hom
-- statement:
--   The Curve Units Order At Infinity construction uses the ord Inf Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveUnitsOrderAtInfinity.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CurveUnitsOrderAtInfinity.lean#L18-L19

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

theorem LateralTheory.E.CurveUnitsOrderAtInfinity.ordInfHom : LateralTheory.E.E4.LeafOrdInfHom := by sorry

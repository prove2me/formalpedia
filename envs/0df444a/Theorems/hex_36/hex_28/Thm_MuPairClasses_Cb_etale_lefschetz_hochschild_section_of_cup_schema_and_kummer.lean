-- Prove2me | Theorems.hex_36.hex_28.Thm_MuPairClasses_Cb_etale_lefschetz_hochschild_section_of_cup_schema_and_kummer
-- name    : MuPairClasses.Cb.etale_lefschetz_hochschild_section_of_cup_schema_and_kummer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:21.43845+00:00
-- url     : https://prove2.me/theorems/3628699b-82f0-58d8-ba72-c8757972bd4e
-- title:
--   Cb: etale lefschetz hochschild section of cup schema and kummer
-- statement:
--   The Cb construction uses the etale lefschetz hochschild section of cup schema and kummer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleLefschetzHochschildSectionOfCupSchemaAndKum.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerExtensions/EtaleLefschetzHochschildSectionOfCupSchemaAndKum.lean#L49-L52

import Mathlib
import Definitions.hex_9c.hex_e6.Def_Development_EtaleCohomology_KummerTheory_LHCutGlue
import Definitions.hex_ab.hex_e9.Def_Development_EtaleCohomology_KummerExtensions_EtaleLefschetzHochschildSectionOfCupSchemaAndKum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem MuPairClasses.Cb.etale_lefschetz_hochschild_section_of_cup_schema_and_kummer :
    LateralTheory.KummerTheory.Dict → LateralTheory.KummerTheory.CupSch → LateralTheory.KummerTheory.Ghost → LateralTheory.KummerTheory.InjSlice → LateralTheory.KummerTheory.StrictHenselization → LateralTheory.KummerTheory.Cont → LateralTheory.KummerTheory.LHCut.LhSec := by sorry

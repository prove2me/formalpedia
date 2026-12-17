-- Prove2me | Theorems.hex_43.hex_23.Thm_P2M_GlobalTheory_RamifiedOnLargePlaces_chrEq_mul__faa7f779378c
-- name    : P2M_GlobalTheory_RamifiedOnLargePlaces_chrEq_mul__faa7f779378c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:43:47.096213+00:00
-- url     : https://prove2.me/theorems/4323a3d1-0e3d-5f13-81d3-30b7b1125289
-- title:
--   P2 M Global Theory Ramified On Large Places chr Eq mul  faa7f779378c: P2 M Global Theory Ramified On Large Places chr Eq mul  faa7f779378c
-- statement:
--   The P2 M Global Theory Ramified On Large Places chr Eq mul  faa7f779378c construction uses the P2 M Global Theory Ramified On Large Places chr Eq mul  faa7f779378c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LargePlaceRatioRamified.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LargePlaceRatioRamified.lean#L13-L18

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_0a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedAbovePlaceOfTrivialUnits
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_67.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistLocalIdentity
import Definitions.hex_98.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LargePlaceRatioRamified
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RamifiedOnLargePlaces

theorem P2M_GlobalTheory_RamifiedOnLargePlaces_chrEq_mul__faa7f779378c {D : D7} {c c' : (AE D)ˣ →* Circle} {χ χ' : Formalism.L2.Host.HChar D.host.E} (h : ChrEq c χ)
    (h' : ChrEq c' χ') : ChrEq (c * c') (χ * χ') := by sorry

alias «GlobalTheory».«RamifiedOnLargePlaces».«chrEq_mul'» := P2M_GlobalTheory_RamifiedOnLargePlaces_chrEq_mul__faa7f779378c

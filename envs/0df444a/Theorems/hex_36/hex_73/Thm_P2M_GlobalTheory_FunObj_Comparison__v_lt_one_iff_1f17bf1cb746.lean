-- Prove2me | Theorems.hex_36.hex_73.Thm_P2M_GlobalTheory_FunObj_Comparison__v_lt_one_iff_1f17bf1cb746
-- name    : P2M_GlobalTheory_FunObj_Comparison__v_lt_one_iff_1f17bf1cb746
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:32:04.941625+00:00
-- url     : https://prove2.me/theorems/367373ec-c824-56e4-8b2b-c7f90375ca1d
-- title:
--   P2 M Global Theory Fun Obj Comparison  v lt one iff 1f17bf1cb746: P2 M Global Theory Fun Obj Comparison  v lt one iff 1f17bf1cb746
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  v lt one iff 1f17bf1cb746 construction uses the P2 M Global Theory Fun Obj Comparison  v lt one iff 1f17bf1cb746 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L455-L458
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L455-L458

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}

theorem P2M_GlobalTheory_FunObj_Comparison__v_lt_one_iff_1f17bf1cb746 {w : Pl D.host.E} (x : Kw w) : Valued.v x < 1 ↔ Valued.v x ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«v_lt_one_iff» := P2M_GlobalTheory_FunObj_Comparison__v_lt_one_iff_1f17bf1cb746

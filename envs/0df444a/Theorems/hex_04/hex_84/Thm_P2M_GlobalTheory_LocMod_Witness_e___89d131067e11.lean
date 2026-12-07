-- Prove2me | Theorems.hex_04.hex_84.Thm_P2M_GlobalTheory_LocMod_Witness_e___89d131067e11
-- name    : P2M_GlobalTheory_LocMod_Witness_e___89d131067e11
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:28:12.34363+00:00
-- url     : https://prove2.me/theorems/0484f4c6-f654-5d69-80df-f7b05cb3aaa9
-- title:
--   P2 M Global Theory Loc Mod Witness e   89d131067e11: P2 M Global Theory Loc Mod Witness e   89d131067e11
-- statement:
--   The P2 M Global Theory Loc Mod Witness e   89d131067e11 construction uses the P2 M Global Theory Loc Mod Witness e   89d131067e11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsUnitarySupportedAtPlaceOfMulEqIdem.lean#L157-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ExistsUnitarySupportedAtPlaceOfMulEqIdem.lean#L157-L157

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContrFactor
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_9b.hex_39.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ReflectionBoostMatrixConjTransposeMulSelf
import Definitions.hex_f3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearOfBilinearSchwartzBruhatProduct
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
open GlobalTheory.LocMod.Witness
open GlobalTheory.SplitHalf
open scoped Topology

theorem P2M_GlobalTheory_LocMod_Witness_e___89d131067e11 (x : k) : p.e * p.ι x = p.ι x := by sorry

alias «GlobalTheory».«LocMod».«Witness».«e_ι» := P2M_GlobalTheory_LocMod_Witness_e___89d131067e11

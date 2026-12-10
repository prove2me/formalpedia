-- Prove2me | Theorems.hex_34.hex_2f.Thm_P2M_GlobalTheory_Mem_Col2_TC_ChTw_Match_carries_one__ac322cf2ac39
-- name    : P2M_GlobalTheory_Mem_Col2_TC_ChTw_Match_carries_one__ac322cf2ac39
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T12:56:44.990148+00:00
-- url     : https://prove2.me/theorems/342fef03-a600-5557-9e26-2bd304d672d7
-- title:
--   P2 M Global Theory Mem Col2 TC Ch Tw Match carries one  ac322cf2ac39: P2 M Global Theory Mem Col2 TC Ch Tw Match carries one  ac322cf2ac39
-- statement:
--   The P2 M Global Theory Mem Col2 TC Ch Tw Match carries one  ac322cf2ac39 construction uses the P2 M Global Theory Mem Col2 TC Ch Tw Match carries one  ac322cf2ac39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalConditionsConjUnitaryKeepsStdLattice.lean#L171-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalConditionsConjUnitaryKeepsStdLattice.lean#L171-L175

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_ec.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDeterminantEqNormOneClassOfLevel
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Definitions.hex_67.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConditionsConjUnitaryKeepsStdLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_Mem_Col2_TC_ChTw_Match_carries_one__ac322cf2ac39 [StarRing E] {N : ℕ} (L : Submodule (𝓞 E) (Fin N → E)) :
    Formalism.L2.Herm.Carries (1 : GL (Fin N) (AfE F E)) L L := by sorry

alias «GlobalTheory».«Mem».«Col2».«TC».«ChTw».«Match».«carries_one'» := P2M_GlobalTheory_Mem_Col2_TC_ChTw_Match_carries_one__ac322cf2ac39

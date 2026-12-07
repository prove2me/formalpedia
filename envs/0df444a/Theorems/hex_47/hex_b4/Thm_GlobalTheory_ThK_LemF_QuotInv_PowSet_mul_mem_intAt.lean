-- Prove2me | Theorems.hex_47.hex_b4.Thm_GlobalTheory_ThK_LemF_QuotInv_PowSet_mul_mem_intAt
-- name    : GlobalTheory.ThK.LemF.QuotInv.PowSet.mul_mem_intAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:14:27.938337+00:00
-- url     : https://prove2.me/theorems/47b4207c-d9da-5aea-a091-208f6297b0fd
-- title:
--   Pow Set: mul mem int At
-- statement:
--   The Pow Set construction uses the mul mem int At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerRelativelyCompact.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerRelativelyCompact.lean#L28-L35

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIsClosed
import Definitions.hex_29.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarRightInvariantCompact
import Definitions.hex_82.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerRelativelyCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv GlobalTheory.ThK.LemF.QuotInv.PowSet

theorem GlobalTheory.ThK.LemF.QuotInv.PowSet.mul_mem_intAt {F : Type} [Field F] [NumberField F] {v : Pl F} {a b : AF F}
    (ha : a ∈ GlobalTheory.LatAtClosed.intAt F v) (hb : b ∈ GlobalTheory.LatAtClosed.intAt F v) :
    a * b ∈ GlobalTheory.LatAtClosed.intAt F v := by sorry

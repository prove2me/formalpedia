-- Prove2me | Theorems.hex_1f.hex_9d.Thm_GlobalTheory_ArchHalfTurn_mul_sgl
-- name    : GlobalTheory.ArchHalfTurn.mul_sgl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T21:20:06.58108+00:00
-- url     : https://prove2.me/theorems/1f9d88d3-5c5d-5d84-90e5-a94152ae8600
-- title:
--   Arch Half Turn: mul sgl
-- statement:
--   The Arch Half Turn construction uses the mul sgl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCharacterMinusOne.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCharacterMinusOne.lean#L80-L86

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_ed.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOne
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchHalfTurn

theorem GlobalTheory.ArchHalfTurn.mul_sgl {F : Type} [Field F] (y : InfiniteAdeleRing F) (v : InfinitePlace F) (c : v.Completion) :
    y * sgl v c = sgl v (y v * c) := by sorry

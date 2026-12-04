-- Prove2me | Theorems.hex_2d.hex_a7.Thm_GlobalTheory_Mem_StagesInhab_ipC_pos
-- name    : GlobalTheory.Mem.StagesInhab.ipC_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:19:55.464484+00:00
-- url     : https://prove2.me/theorems/2da761e4-d27c-5768-a9c5-5b1d31a76a23
-- title:
--   Stages Inhab: ip C pos
-- statement:
--   The Stages Inhab construction uses the ip C pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPreHasLetters.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPreHasLetters.lean#L32-L43

import Mathlib
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_e2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColsRowsRestPos
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup
import Definitions.hex_f6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InhabitedStage
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_4c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocStageInhabited
import Definitions.hex_44.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInnerProductSpace
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatBoundPre
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory.Mem.StagesInhab

theorem GlobalTheory.Mem.StagesInhab.ipC_pos (B : Base) (u : B.Word)
    (φ : ((ColsModel.cols B).mem u).C.cls 0 → ((ColsModel.cols B).mem u).C.Y 0 → ℂ) (hφ : φ ≠ 0) :
    0 < (((ColsModel.cols B).fm u).ipC 0 φ φ).re := by sorry

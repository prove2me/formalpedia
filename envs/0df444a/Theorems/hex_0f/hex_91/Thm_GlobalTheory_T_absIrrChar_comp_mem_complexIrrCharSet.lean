-- Prove2me | Theorems.hex_0f.hex_91.Thm_GlobalTheory_T_absIrrChar_comp_mem_complexIrrCharSet
-- name    : GlobalTheory.T.absIrrChar_comp_mem_complexIrrCharSet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:24:05.14867+00:00
-- url     : https://prove2.me/theorems/0f917450-97d5-5f49-b95f-7e7b14a2d334
-- title:
--   T: abs Irr Char comp mem complex Irr Char Set
-- statement:
--   The T construction uses the abs Irr Char comp mem complex Irr Char Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrCharCompMemComplexIrrCharSetStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbsIrrCharCompMemComplexIrrCharSetStatement.lean#L7-L8

import Mathlib
import Definitions.hex_54.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharCompMemComplexIrrCharSet
import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharCompMemComplexIrrCharSetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.absIrrChar_comp_mem_complexIrrCharSet : ∀ {G : Type} [inst : Group G] [inst_1 : Fintype G] {K : Type} [inst_2 : Field K] [inst_3 : CharZero K] (σ : K →+* ℂ) (χ : G → K), IsAbsIrrChar χ → (fun g => σ (χ g)) ∈ Formalism.L2.Col.gxIrrSet (G := G) ℂ := by sorry

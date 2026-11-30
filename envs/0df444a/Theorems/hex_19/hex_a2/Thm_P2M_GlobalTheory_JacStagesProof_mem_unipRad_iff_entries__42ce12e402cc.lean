-- Prove2me | Theorems.hex_19.hex_a2.Thm_P2M_GlobalTheory_JacStagesProof_mem_unipRad_iff_entries__42ce12e402cc
-- name    : P2M_GlobalTheory_JacStagesProof_mem_unipRad_iff_entries__42ce12e402cc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:25:00.982248+00:00
-- url     : https://prove2.me/theorems/19a2b66c-a648-50fd-808c-c87603b4a6bf
-- title:
--   P2 M Global Theory Jac Stages Proof mem unip Rad iff entries  42ce12e402cc: P2 M Global Theory Jac Stages Proof mem unip Rad iff entries  42ce12e402cc
-- statement:
--   The P2 M Global Theory Jac Stages Proof mem unip Rad iff entries  42ce12e402cc construction uses the P2 M Global Theory Jac Stages Proof mem unip Rad iff entries  42ce12e402cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetModuleInStagesRefinedBlocks.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetModuleInStagesRefinedBlocks.lean#L15-L34

import Mathlib
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinSigmaFinEquivSymmStrictMonoToLex
import Definitions.hex_a8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicModulusSqrtCharRefinedBlocksInStagesStatement
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetModuleInStagesRefinedBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.JacStages
open GlobalTheory GlobalTheory.JacStagesProof
open Matrix
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_JacStagesProof_mem_unipRad_iff_entries__42ce12e402cc {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
    [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
    {e : (Σ a, m a) ≃ n} {g : GL n R} :
    g ∈ unipRad R e ↔ ∀ i j, ¬ blk e i < blk e j → (g : Matrix n n R) i j = (1 : Matrix n n R) i j := by sorry

alias «GlobalTheory».«JacStagesProof».«mem_unipRad_iff_entries'» := P2M_GlobalTheory_JacStagesProof_mem_unipRad_iff_entries__42ce12e402cc

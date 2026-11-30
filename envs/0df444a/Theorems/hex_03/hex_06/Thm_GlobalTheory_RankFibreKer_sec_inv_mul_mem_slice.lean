-- Prove2me | Theorems.hex_03.hex_06.Thm_GlobalTheory_RankFibreKer_sec_inv_mul_mem_slice
-- name    : GlobalTheory.RankFibreKer.sec_inv_mul_mem_slice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T19:14:10.79546+00:00
-- url     : https://prove2.me/theorems/0306bdcf-bda5-4d83-8d52-df7685817d69
-- title:
--   Rank Fibre Ker: sec inv mul mem slice
-- statement:
--   The Rank Fibre Ker construction uses the sec inv mul mem slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionInverseIntoSlice.lean#L16-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionInverseIntoSlice.lean#L16-L39

import Mathlib
import Definitions.hex_a4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmAOneApply
import Definitions.hex_db.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionInverseIntoSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory ValuativeRel GlobalTheory.SplitFlip GlobalTheory.SmGL GlobalTheory.WeilM GlobalTheory.RankFibre GlobalTheory.SplitWeil GlobalTheory.RankFibreKer
open GlobalTheory GlobalTheory.RankFibreKer

theorem GlobalTheory.RankFibreKer.sec_inv_mul_mem_slice : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a d : ℕ) (Y : Matrix (Fin a) (Fin d) k) (J : Fin a ↪ Fin d), IsFirstMax Y J →
    ((sec Y)⁻¹).val * Y ∈ slice k a d := by sorry

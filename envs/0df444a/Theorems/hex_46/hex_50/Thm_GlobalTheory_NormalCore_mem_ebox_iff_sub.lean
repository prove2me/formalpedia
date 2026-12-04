-- Prove2me | Theorems.hex_46.hex_50.Thm_GlobalTheory_NormalCore_mem_ebox_iff_sub
-- name    : GlobalTheory.NormalCore.mem_ebox_iff_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:25:52.381684+00:00
-- url     : https://prove2.me/theorems/46500d9b-8abb-5273-9c6e-e73b99dbebce
-- title:
--   Normal Core: mem ebox iff sub
-- statement:
--   The Normal Core construction uses the mem ebox iff sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RefinedBoxDisjointCover.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RefinedBoxDisjointCover.lean#L19-L21

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_31.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopen
import Definitions.hex_e7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinedBoxDisjointCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.mem_ebox_iff_sub {A D : Type} (ϖ : kˣ) (C Y : Matrix A D k) (r : A → D → ℕ) :
    Y ∈ ebox ϖ C r ↔ Y - C ∈ ebox ϖ 0 r := by sorry

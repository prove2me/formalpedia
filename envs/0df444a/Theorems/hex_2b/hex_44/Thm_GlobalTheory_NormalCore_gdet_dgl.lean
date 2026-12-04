-- Prove2me | Theorems.hex_2b.hex_44.Thm_GlobalTheory_NormalCore_gdet_dgl
-- name    : GlobalTheory.NormalCore.gdet_dgl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:19:27.985458+00:00
-- url     : https://prove2.me/theorems/2b449202-61d6-5615-b158-096642e5fe7e
-- title:
--   Normal Core: gdet dgl
-- statement:
--   The Normal Core construction uses the gdet dgl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledBoxRadiiAtEntry.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledBoxRadiiAtEntry.lean#L69-L74

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.NormalCore
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.gdet_dgl {m : ℕ} (i₀ : Fin m) (t : kˣ) : gdet (dgl i₀ t) = t := by sorry

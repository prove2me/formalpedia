-- Prove2me | Theorems.hex_2c.hex_44.Thm_GlobalTheory_NormalCore_UnipMove_ebox_zero_add
-- name    : GlobalTheory.NormalCore.UnipMove.ebox_zero_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:56:15.120654+00:00
-- url     : https://prove2.me/theorems/2c44a598-52ce-5cab-a352-d066c576b3bb
-- title:
--   Unip Move: ebox zero add
-- statement:
--   The Unip Move construction uses the ebox zero add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L37-L40

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExists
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
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.UnipMove
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.UnipMove.ebox_zero_add {m l : ℕ} {ϖ : kˣ} {X Y : Matrix (Fin m) (Fin l) k} {r : Fin m → Fin l → ℕ}
    (hX : X ∈ ebox ϖ 0 r) (hY : Y ∈ ebox ϖ 0 r) : X + Y ∈ ebox ϖ 0 r := by sorry

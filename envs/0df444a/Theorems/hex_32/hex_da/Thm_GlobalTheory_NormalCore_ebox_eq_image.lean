-- Prove2me | Theorems.hex_32.hex_da.Thm_GlobalTheory_NormalCore_ebox_eq_image
-- name    : GlobalTheory.NormalCore.ebox_eq_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:58:17.277727+00:00
-- url     : https://prove2.me/theorems/32da4236-fabc-50dd-ba2b-1b1645b90b3c
-- title:
--   Normal Core: ebox eq image
-- statement:
--   The Normal Core construction uses the ebox eq image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EboxIsClopen.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EboxIsClopen.lean#L19-L31

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_31.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopen
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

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

theorem GlobalTheory.NormalCore.ebox_eq_image {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {A D : Type} (ϖ : kˣ) (C : Matrix A D k) (r : A → D → ℕ) :
    ebox ϖ C r = (fun Y : Matrix A D k => Matrix.of fun i j => C i j + ((ϖ ^ r i j : kˣ) : k) * Y i j) ''
      {Y | ∀ i j, Y i j ∈ 𝒪[k]} := by sorry

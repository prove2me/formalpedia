-- Prove2me | Theorems.hex_10.hex_66.Thm_GlobalTheory_NormalCore_Normalize_bdd_mono
-- name    : GlobalTheory.NormalCore.Normalize.bdd_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:58:46.396653+00:00
-- url     : https://prove2.me/theorems/10664892-08c6-5b97-8b77-58b9fe54ce40
-- title:
--   Normalize: bdd mono
-- statement:
--   The Normalize construction uses the bdd mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L23-L24

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExists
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
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.Normalize
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.Normalize.bdd_mono {A B : Type} {c c' : ValueGroupWithZero k} {X : Matrix A B k} (hX : Bdd c X) (h : c ≤ c') :
    Bdd c' X := by sorry

-- Prove2me | Theorems.hex_40.hex_1b.Thm_GlobalTheory_NormalCore_Normalize_exists_inv_of_bdd_sub_one
-- name    : GlobalTheory.NormalCore.Normalize.exists_inv_of_bdd_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:57:44.695294+00:00
-- url     : https://prove2.me/theorems/401b5ec4-1eac-523a-8ee2-f9afc047a823
-- title:
--   Normalize: exists inv of bdd sub one
-- statement:
--   The Normalize construction uses the exists inv of bdd sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L42-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRightInverseExists.lean#L42-L70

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

theorem GlobalTheory.NormalCore.Normalize.exists_inv_of_bdd_sub_one {n : Type} [Fintype n] [DecidableEq n] {ϖ : kˣ} (hϖ : IsUnif ϖ)
    (M : Matrix n n k) (hM : Bdd (valuation k (ϖ : k)) (M - 1)) : ∃ N : Matrix n n k, Bdd 1 N ∧ M * N = 1 := by sorry

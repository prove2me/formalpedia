-- Prove2me | Theorems.hex_40.hex_96.Thm_GlobalTheory_LeviCut_adj_commutator_of_adjBdd
-- name    : GlobalTheory.LeviCut.adj_commutator_of_adjBdd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:37:02.22433+00:00
-- url     : https://prove2.me/theorems/4096af8b-7afc-5266-b97b-75b4dd611bc0
-- title:
--   Levi Cut: adj commutator of adj Bdd
-- statement:
--   The Levi Cut construction uses the adj commutator of adj Bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointActionEndomorphismWeightBound.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjointActionEndomorphismWeightBound.lean#L17-L22

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_35.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointActionEndomorphismWeightBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
open GlobalTheory GlobalTheory.LeviCut

theorem GlobalTheory.LeviCut.adj_commutator_of_adjBdd {A : Type} [Ring A] [Algebra ℚ A] (x y : A) :
    adj x * adj y - adj y * adj x = adj (x * y - y * x) := by sorry

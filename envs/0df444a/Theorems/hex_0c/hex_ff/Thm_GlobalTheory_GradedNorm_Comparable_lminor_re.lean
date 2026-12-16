-- Prove2me | Theorems.hex_0c.hex_ff.Thm_GlobalTheory_GradedNorm_Comparable_lminor_re
-- name    : GlobalTheory.GradedNorm.Comparable.lminor_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:10:48.90046+00:00
-- url     : https://prove2.me/theorems/0cff415d-6c6a-55dc-8c9e-7f000197e7d4
-- title:
--   Comparable: lminor re
-- statement:
--   The Comparable construction uses the lminor re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGradedNormLeOfComparable.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGradedNormLeOfComparable.lean#L18-L21

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparable
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.GradedNorm GlobalTheory.GradedNorm.Comparable
open Matrix ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.GradedNorm.Comparable.lminor_re {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : M.PosDef) (k : Fin (n + 1)) :
    0 < (lminor M k).re ∧ ((lminor M k).re : ℂ) = lminor M k := by sorry

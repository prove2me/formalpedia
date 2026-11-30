-- Prove2me | Theorems.hex_08.hex_41.Thm_GroundTheory_Global_SecondInequalityRoots_index_le_of_finrank_eq
-- name    : GroundTheory.Global.SecondInequalityRoots.index_le_of_finrank_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:45:38.733413+00:00
-- url     : https://prove2.me/theorems/08419a27-3d14-5309-872d-4c9db18757e2
-- title:
--   Second Inequality Roots: index le of finrank eq
-- statement:
--   The Second Inequality Roots construction uses the index le of finrank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Reduction.lean#L15-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SecondInequality/Reduction.lean#L15-L67

import Mathlib
import Definitions.hex_1d.hex_a8.Def_GroundTheory_GlobalFields_SecondInequality_PrimeDegree
import Definitions.hex_ff.hex_f9.Def_GroundTheory_GlobalFields_SecondInequality_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField Module IntermediateField
universe u

theorem GroundTheory.Global.SecondInequalityRoots.index_le_of_finrank_eq (hR : SecondInequalityRoots.{u}) (n : ℕ) :
    ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)], finrank K L = n →
      (ideleClassNorm K L).range.index ≠ 0 ∧ (ideleClassNorm K L).range.index ≤ n := by sorry

-- Prove2me | Theorems.hex_45.hex_7b.Thm_Formalism_BranchingDeterminantCap_bm_ndEul_eq
-- name    : Formalism.BranchingDeterminantCap.bm_ndEul_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:23:52.943936+00:00
-- url     : https://prove2.me/theorems/457ba98f-0af6-406f-b2b9-68e2065e3176
-- title:
--   Branching Determinant Cap: bm nd Eul eq
-- statement:
--   The Branching Determinant Cap construction uses the bm nd Eul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L336-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/BranchSandwichDivisors/BranchIsometryProofs/BranchMap.lean#L336-L338

import Mathlib
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Definitions.hex_fe.hex_77.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MemBranchRangeOfDefectEq
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open Formalism Formalism.BranchingDeterminantCap

theorem Formalism.BranchingDeterminantCap.bm_ndEul_eq (R : Type*) [CommRing R] (n : ℕ) (s : Fin n) :
    ndEul R (n + 1) n s = bmE R n s s + bmZ R n s s := by sorry

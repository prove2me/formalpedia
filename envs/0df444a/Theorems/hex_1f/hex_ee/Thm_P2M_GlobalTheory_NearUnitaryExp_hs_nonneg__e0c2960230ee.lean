-- Prove2me | Theorems.hex_1f.hex_ee.Thm_P2M_GlobalTheory_NearUnitaryExp_hs_nonneg__e0c2960230ee
-- name    : P2M_GlobalTheory_NearUnitaryExp_hs_nonneg__e0c2960230ee
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:01:10.92431+00:00
-- url     : https://prove2.me/theorems/1feeb831-9be9-4d9b-bbb5-ca1f6b37bfef
-- title:
--   P2 M Global Theory Near Unitary Exp hs nonneg  e0c2960230ee: P2 M Global Theory Near Unitary Exp hs nonneg  e0c2960230ee
-- statement:
--   The P2 M Global Theory Near Unitary Exp hs nonneg  e0c2960230ee construction uses the P2 M Global Theory Near Unitary Exp hs nonneg  e0c2960230ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormExpSubOneLeExpNorm.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormExpSubOneLeExpNorm.lean#L29-L30

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory
open GlobalTheory.NearUnitaryExp
open scoped Matrix.Norms.Frobenius
variable {n : ℕ}

theorem P2M_GlobalTheory_NearUnitaryExp_hs_nonneg__e0c2960230ee (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ hs A := by sorry

alias «GlobalTheory».«NearUnitaryExp».«hs_nonneg'» := P2M_GlobalTheory_NearUnitaryExp_hs_nonneg__e0c2960230ee

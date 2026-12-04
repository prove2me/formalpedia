-- Prove2me | Theorems.hex_07.hex_14.Thm_GlobalTheory_TypeSum_CasBasis_PB_pList_eq
-- name    : GlobalTheory.TypeSum.CasBasis.PB.pList_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:43:34.719421+00:00
-- url     : https://prove2.me/theorems/07146667-0775-5e1d-8b7c-0f9e6a8a9b9a
-- title:
--   PB: p List eq
-- statement:
--   The PB construction uses the p List eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceHermitianOrthonormalBasisMulEqIte.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceHermitianOrthonormalBasisMulEqIte.lean#L33-L33

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_45.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIte
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.TypeSum.CasBasis.PB
variable {n : ℕ}

theorem GlobalTheory.TypeSum.CasBasis.PB.pList_eq (ε : Fin n → Bool) : pList ε = (pairs ε false).flatMap f := by sorry

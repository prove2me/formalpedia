-- Prove2me | Theorems.hex_11.hex_96.Thm_GlobalTheory_TypeSum_CasBasis_unitE_apply_eq_zero_of_sign
-- name    : GlobalTheory.TypeSum.CasBasis.unitE_apply_eq_zero_of_sign
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:15:59.734102+00:00
-- url     : https://prove2.me/theorems/1196976e-ef98-53f6-83bf-63e7e28fe817
-- title:
--   Cas Basis: unit E apply eq zero of sign
-- statement:
--   The Cas Basis construction uses the unit E apply eq zero of sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceSkewHermitianMulHermitianOrthonormalBasis.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceSkewHermitianMulHermitianOrthonormalBasis.lean#L7-L11

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceSkewHermitianMulHermitianOrthonormalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis

theorem GlobalTheory.TypeSum.CasBasis.unitE_apply_eq_zero_of_sign {n : ℕ} {ε : Fin n → Bool} {i j a b : Fin n}
    (h : (ε i = ε j) ≠ (ε a = ε b)) : unitE i j a b = 0 := by sorry

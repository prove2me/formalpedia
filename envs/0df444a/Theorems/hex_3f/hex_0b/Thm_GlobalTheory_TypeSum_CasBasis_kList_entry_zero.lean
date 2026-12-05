-- Prove2me | Theorems.hex_3f.hex_0b.Thm_GlobalTheory_TypeSum_CasBasis_kList_entry_zero
-- name    : GlobalTheory.TypeSum.CasBasis.kList_entry_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:50:19.429429+00:00
-- url     : https://prove2.me/theorems/3f0b7263-9c7b-50ee-a89c-67df183ce224
-- title:
--   Cas Basis: k List entry zero
-- statement:
--   The Cas Basis construction uses the k List entry zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceSkewHermitianMulHermitianOrthonormalBasis.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ReTraceSkewHermitianMulHermitianOrthonormalBasis.lean#L13-L32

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

theorem GlobalTheory.TypeSum.CasBasis.kList_entry_zero {n : ℕ} {ε : Fin n → Bool} {X : Mx n} (hX : X ∈ kList ε) {a b : Fin n}
    (hab : ε a ≠ ε b) : X a b = 0 := by sorry

-- Prove2me | Theorems.hex_2c.hex_1a.Thm_UpperTheory_Reformulated_B_S3_single_mem
-- name    : UpperTheory.Reformulated.B.S3.single_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:57:40.782851+00:00
-- url     : https://prove2.me/theorems/2c1aa3be-fd97-4fa3-ac1f-a88a7d4e129c
-- title:
--   S3: single mem
-- statement:
--   The S3 construction uses the single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ProdMulMem.lean#L17-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ProdMulMem.lean#L17-L32

import Mathlib
import Definitions.hex_1d.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ProdMulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.S3

theorem UpperTheory.Reformulated.B.S3.single_mem {k : Type} [Field k] {n : ℕ} (W : Submodule k (Fin n → k)) (d : Fin n → k) (hd : Function.Injective d)
    (hW : ∀ v ∈ W, (Matrix.diagonal d).mulVec v ∈ W) (v : Fin n → k) (hv : v ∈ W) (i : Fin n) (hi : v i ≠ 0) :
    (Pi.single i 1 : Fin n → k) ∈ W := by sorry

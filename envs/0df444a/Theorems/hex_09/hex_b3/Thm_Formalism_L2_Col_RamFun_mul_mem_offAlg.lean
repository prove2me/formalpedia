-- Prove2me | Theorems.hex_09.hex_b3.Thm_Formalism_L2_Col_RamFun_mul_mem_offAlg
-- name    : Formalism.L2.Col.RamFun.mul_mem_offAlg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:26:10.244376+00:00
-- url     : https://prove2.me/theorems/09b37e7c-95b3-5860-b91d-71c4390a569a
-- title:
--   Ram Fun: mul mem off Alg
-- statement:
--   The Ram Fun construction uses the mul mem off Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L53-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L53-L68

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.RamFun
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]

theorem Formalism.L2.Col.RamFun.mul_mem_offAlg (i : ι) {x y : Module.End K ((∀ i, G i) → M)} (hx : x ∈ offAlg K G M i)
    (hy : y ∈ offAlg K G M i) : x * y ∈ offAlg K G M i := by sorry

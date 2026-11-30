-- Prove2me | Theorems.hex_12.hex_36.Thm_GroundTheory_Global_InfinitePlace_algebraMap_norm_eq_norm_tmul
-- name    : GroundTheory.Global.InfinitePlace.algebraMap_norm_eq_norm_tmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T23:40:03.304808+00:00
-- url     : https://prove2.me/theorems/1236ab1c-f22c-4dcf-a834-0c3676f6a615
-- title:
--   Infinite Place: algebra Map norm eq norm tmul
-- statement:
--   The Infinite Place construction uses the algebra Map norm eq norm tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SemilocalAlgebras/Infinite.lean#L244-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SemilocalAlgebras/Infinite.lean#L244-L247

import Mathlib
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped NumberField.LiesOver TensorProduct
open GroundTheory.Global.InfinitePlace
variable {K L : Type*} [Field K] [Field L] [Algebra K L] (v : InfinitePlace K)
variable [NumberField K] [NumberField L]

theorem GroundTheory.Global.InfinitePlace.algebraMap_norm_eq_norm_tmul (l : L) :
    algebraMap K v.Completion (Algebra.norm K l) =
      Algebra.norm v.Completion ((1 : v.Completion) ⊗ₜ[K] l) := by sorry

-- Prove2me | Theorems.hex_0b.hex_e4.Thm_GroundTheory_Automorphic_mem_range_infiniteLocalNorm_iff
-- name    : GroundTheory.Automorphic.mem_range_infiniteLocalNorm_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:37:25.618964+00:00
-- url     : https://prove2.me/theorems/0be4f808-8ebe-53af-86a9-88e1f6406702
-- title:
--   Automorphic: mem range infinite Local Norm iff
-- statement:
--   The Automorphic construction uses the mem range infinite Local Norm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianNormLocal.lean#L154-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianNormLocal.lean#L154-L184

import Mathlib
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module TensorProduct
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.SemiLocal
open scoped NumberField.LiesOver
variable {L : Type*} [Field L] [NumberField L] (d : L) [Fact (∀ r : L, r ^ 2 ≠ d + 0 * r)]

theorem GroundTheory.Automorphic.mem_range_infiniteLocalNorm_iff (w : InfinitePlace L) (β : (w.Completion)ˣ) :
    β ∈ (IdeleNorm.infiniteLocalNorm (QuadraticAlgebra L d 0) w).range ↔
      ∃ x y : w.Completion, x ^ 2 - algebraMap L _ d * y ^ 2 = β := by sorry

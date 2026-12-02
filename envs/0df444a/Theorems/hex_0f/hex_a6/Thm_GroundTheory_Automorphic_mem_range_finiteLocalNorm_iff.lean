-- Prove2me | Theorems.hex_0f.hex_a6.Thm_GroundTheory_Automorphic_mem_range_finiteLocalNorm_iff
-- name    : GroundTheory.Automorphic.mem_range_finiteLocalNorm_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:37:22.603496+00:00
-- url     : https://prove2.me/theorems/0fa668d9-7dd0-5c03-a740-f1e407e815bd
-- title:
--   Automorphic: mem range finite Local Norm iff
-- statement:
--   The Automorphic construction uses the mem range finite Local Norm iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianNormLocal.lean#L122-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianNormLocal.lean#L122-L152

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

theorem GroundTheory.Automorphic.mem_range_finiteLocalNorm_iff (w : HeightOneSpectrum (𝓞 L))
    (β : (w.adicCompletion L)ˣ) :
    β ∈ (IdeleNorm.finiteLocalNorm (QuadraticAlgebra L d 0) w).range ↔
      ∃ x y : w.adicCompletion L, x ^ 2 - algebraMap L _ d * y ^ 2 = β := by sorry

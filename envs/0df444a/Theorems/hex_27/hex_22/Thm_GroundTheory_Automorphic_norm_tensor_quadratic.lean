-- Prove2me | Theorems.hex_27.hex_22.Thm_GroundTheory_Automorphic_norm_tensor_quadratic
-- name    : GroundTheory.Automorphic.norm_tensor_quadratic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:37:23.207657+00:00
-- url     : https://prove2.me/theorems/272208be-015b-5790-ba51-32dbbb149190
-- title:
--   Automorphic: norm tensor quadratic
-- statement:
--   The Automorphic construction uses the norm tensor quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianNormLocal.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianNormLocal.lean#L116-L120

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
omit [NumberField L]

theorem GroundTheory.Automorphic.norm_tensor_quadratic (R : Type*) [CommRing R] [Algebra L R]
    (z : R ⊗[L] QuadraticAlgebra L d 0) :
    Algebra.norm R z = (quadTensorEquiv d R z).re ^ 2 -
      algebraMap L R d * (quadTensorEquiv d R z).im ^ 2 := by sorry

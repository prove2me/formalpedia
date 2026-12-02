-- Prove2me | Theorems.hex_0f.hex_50.Thm_GroundTheory_Global_eq_zero_of_aeval_genX_add_mul_genY
-- name    : GroundTheory.Global.eq_zero_of_aeval_genX_add_mul_genY
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:00:35.598487+00:00
-- url     : https://prove2.me/theorems/0f506fa4-06f4-5d5a-8fd3-83fc3daa2b9f
-- title:
--   Global: eq zero of aeval gen X add mul gen Y
-- statement:
--   The Global construction uses the eq zero of aeval gen X add mul gen Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DualDescentField.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DualDescentField.lean#L14-L21

import Mathlib
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange
import Definitions.hex_89.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff CoordinateRing)
open scoped Polynomial.Bivariate
universe u

theorem GroundTheory.Global.eq_zero_of_aeval_genX_add_mul_genY {K : Type*} [Field K] (V : WeierstrassCurve K)
    {P Q : K[X]} (h : aeval (genX V) P + aeval (genX V) Q * genY V = 0) : P = 0 ∧ Q = 0 := by sorry

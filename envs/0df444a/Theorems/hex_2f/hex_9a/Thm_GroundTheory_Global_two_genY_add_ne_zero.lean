-- Prove2me | Theorems.hex_2f.hex_9a.Thm_GroundTheory_Global_two_genY_add_ne_zero
-- name    : GroundTheory.Global.two_genY_add_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:21:28.448487+00:00
-- url     : https://prove2.me/theorems/2f9a9a52-dc03-4967-944c-a1a6fb394b4b
-- title:
--   Global: two gen Y add ne zero
-- statement:
--   The Global construction uses the two gen Y add ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeDegree.lean#L29-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/BaseChangeDegree.lean#L29-L60

import Mathlib
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_df.hex_2b.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeDegree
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
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
open scoped Polynomial.Bivariate
universe u
variable {F : Type u} [Field F] (E : WeierstrassCurve F)

theorem GroundTheory.Global.two_genY_add_ne_zero [E.IsElliptic] :
    (2 : E.toAffine.FunctionField) * genY E + algebraMap F _ E.a₁ * genX E +
      algebraMap F _ E.a₃ ≠ 0 := by sorry

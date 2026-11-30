-- Prove2me | Theorems.hex_43.hex_a6.Thm_GroundTheory_Global_isogenyPullback_mulIsogeny
-- name    : GroundTheory.Global.isogenyPullback_mulIsogeny
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:12.44521+00:00
-- url     : https://prove2.me/theorems/43a68c87-b364-5644-8956-405ed09ad3ea
-- title:
--   Global: isogeny Pullback mul Isogeny
-- statement:
--   The Global construction uses the isogeny Pullback mul Isogeny property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Differential.lean#L522-L528
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/Differential.lean#L522-L528

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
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
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff nonsingular_iff')
universe u v
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic]
variable {E} {E' : WeierstrassCurve F} [E'.IsElliptic]
variable (E)

theorem GroundTheory.Global.isogenyPullback_mulIsogeny (n : ℤ) (hn : n ≠ 0) :
    isogenyPullback (mulIsogeny E n hn) (invariantDifferential E) =
      (n : E.toAffine.FunctionField) • invariantDifferential E := by sorry

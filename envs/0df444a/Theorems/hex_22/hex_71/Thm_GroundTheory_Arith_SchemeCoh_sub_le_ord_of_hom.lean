-- Prove2me | Theorems.hex_22.hex_71.Thm_GroundTheory_Arith_SchemeCoh_sub_le_ord_of_hom
-- name    : GroundTheory.Arith.SchemeCoh.sub_le_ord_of_hom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:35:37.982226+00:00
-- url     : https://prove2.me/theorems/227100fc-687b-47f7-91f3-f6d2077c4fe3
-- title:
--   Scheme Coh: sub le ord of hom
-- statement:
--   The Scheme Coh construction uses the sub le ord of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheafIso.lean#L249-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheafIso.lean#L249-L268

import Mathlib
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
import Definitions.hex_53.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheafIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]

theorem GroundTheory.Arith.SchemeCoh.sub_le_ord_of_hom {D E : WeilDivisor X} (φ : divisorSheaf D ⟶ divisorSheaf E)
    {c : X.functionField} (hc0 : c ≠ 0)
    (hc : ∀ (V : (Opens X)ᵒᵖ) (f : divisorSections D V.unop) (y : V.unop),
      ((φ.val.app V).hom f : divisorSections E V.unop).1 y = f.1 y * c)
    (Z : PrimeDivisor X) : D Z - E Z ≤ Z.ord c := by sorry

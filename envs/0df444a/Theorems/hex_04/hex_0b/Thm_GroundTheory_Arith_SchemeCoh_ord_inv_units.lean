-- Prove2me | Theorems.hex_04.hex_0b.Thm_GroundTheory_Arith_SchemeCoh_ord_inv_units
-- name    : GroundTheory.Arith.SchemeCoh.ord_inv_units
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:35:06.741257+00:00
-- url     : https://prove2.me/theorems/040be6a3-0434-4adf-a160-e8f358741815
-- title:
--   Scheme Coh: ord inv units
-- statement:
--   The Scheme Coh construction uses the ord inv units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheafIso.lean#L243-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheafIso.lean#L243-L247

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

theorem GroundTheory.Arith.SchemeCoh.ord_inv_units (Z : PrimeDivisor X) (g : (X.functionField)ˣ) :
    Z.ord ((g⁻¹ : (X.functionField)ˣ) : X.functionField) = - Z.ord (g : X.functionField) := by sorry

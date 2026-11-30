-- Prove2me | Theorems.hex_28.hex_c5.Thm_GroundTheory_Arith_SchemeCoh_exists_principal_of_iso
-- name    : GroundTheory.Arith.SchemeCoh.exists_principal_of_iso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:35:07.982457+00:00
-- url     : https://prove2.me/theorems/28c57c34-c8a8-472e-834d-5897819dc452
-- title:
--   Scheme Coh: exists principal of iso
-- statement:
--   The Scheme Coh construction uses the exists principal of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheafIso.lean#L270-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/WeilDivisorSheafIso.lean#L270-L299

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

theorem GroundTheory.Arith.SchemeCoh.exists_principal_of_iso {D E : WeilDivisor X} (e : divisorSheaf D ≅ divisorSheaf E) :
    ∃ c : (X.functionField)ˣ, D - E = principalDivisor (Additive.ofMul c) := by sorry

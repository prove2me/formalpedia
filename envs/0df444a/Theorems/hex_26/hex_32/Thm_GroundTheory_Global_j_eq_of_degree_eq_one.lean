-- Prove2me | Theorems.hex_26.hex_32.Thm_GroundTheory_Global_j_eq_of_degree_eq_one
-- name    : GroundTheory.Global.j_eq_of_degree_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T01:01:13.053472+00:00
-- url     : https://prove2.me/theorems/26323b77-b518-521e-9d8f-73572a82d841
-- title:
--   Global: j eq of degree eq one
-- statement:
--   The Global construction uses the j eq of degree eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/IsogenyDegreeOne.lean#L247-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/IsogenyDegreeOne.lean#L247-L260

import Mathlib
import Definitions.hex_84.hex_6c.Def_GroundTheory_GlobalFields_ComplexMultiplication_InseparableFrobeniusFactor
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_17.hex_24.Def_GroundTheory_GlobalFields_ComplexMultiplication_VariableChangePoints
import Definitions.hex_0b.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescentBase
import Definitions.hex_7a.hex_1c.Def_GroundTheory_GlobalFields_ComplexMultiplication_IsogenyDegreeOne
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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField GroundTheory.Arith.Abelian
universe u
variable {F : Type u} [Field F]

theorem GroundTheory.Global.j_eq_of_degree_eq_one {A B : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
    (ψ : Isogeny A B) (h : ψ.degree = 1) : B.j = A.j := by sorry

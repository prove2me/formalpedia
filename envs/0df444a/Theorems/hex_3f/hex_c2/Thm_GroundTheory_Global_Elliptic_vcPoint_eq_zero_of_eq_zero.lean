-- Prove2me | Theorems.hex_3f.hex_c2.Thm_GroundTheory_Global_Elliptic_vcPoint_eq_zero_of_eq_zero
-- name    : GroundTheory.Global.Elliptic.vcPoint_eq_zero_of_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T19:01:53.084189+00:00
-- url     : https://prove2.me/theorems/3fc2be31-284f-508e-8b53-efdb3ed30819
-- title:
--   Elliptic: vc Point eq zero of eq zero
-- statement:
--   The Elliptic construction uses the vc Point eq zero of eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFrobenius.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/MainTheoremFrobenius.lean#L39-L42

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
import Definitions.hex_35.hex_a2.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremPointHom
import Definitions.hex_b0.hex_d8.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremReduction
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Definitions.hex_d3.hex_fe.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module IsDedekindDomain IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
  GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {F : Type*} [Field F] [DecidableEq F]
omit [DecidableEq F]

theorem GroundTheory.Global.Elliptic.vcPoint_eq_zero_of_eq_zero {V₁ V₂ : WeierstrassCurve F} (C : VariableChange F)
    (h : C • V₁ = V₂) {X : V₁.toAffine.Point} (hX : X = 0) : vcPoint C h X = 0 := by sorry

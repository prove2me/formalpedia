-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.vcPoint_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T19:05:56.703467+00:00
-- url     : https://prove2.me/submissions/7ce52c7f-9cff-4537-9762-2ba0face03a2

import Mathlib
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_24.hex_e1.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismPoints
import Definitions.hex_96.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_DegreeOneAutomorphismLift
import Definitions.hex_35.hex_a2.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremPointHom
import Definitions.hex_b0.hex_d8.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremReduction
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Definitions.hex_d3.hex_fe.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremFrobenius
import Theorems.hex_47.hex_63.Thm_GroundTheory_Arith_Abelian_vcPointEquiv_apply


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
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {V₁ V₂ : WeierstrassCurve F} (C : VariableChange F) (h : C • V₁ = V₂)
    (n : ℕ) (X : V₁.toAffine.Point) : n • vcPoint C h X = vcPoint C h (n • X) := by
  rw [← vcPointEquiv_apply, ← vcPointEquiv_apply, map_nsmul]
end GroundTheory.Global.Elliptic

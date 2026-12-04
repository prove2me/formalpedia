-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.ELL.isAlgebraic_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:24.893855+00:00
-- url     : https://prove2.me/submissions/b9cf81e9-1c62-4551-8b02-9866cbc76648

import Mathlib
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
import Theorems.hex_e0.hex_b8.Thm_GroundTheory_Global_Elliptic_ELL_finite_range_conj
import Theorems.hex_a0.hex_3c.Thm_GroundTheory_Global_Complex_isAlgebraic_of_finite_conjugates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IntermediateField
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K]
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
namespace ELL
theorem _root_.solution (x : ELL K) : IsAlgebraic ℚ (ELL.j x) :=
  Complex.isAlgebraic_of_finite_conjugates (ELL.finite_range_conj hK x)
end ELL
end GroundTheory.Global.Elliptic

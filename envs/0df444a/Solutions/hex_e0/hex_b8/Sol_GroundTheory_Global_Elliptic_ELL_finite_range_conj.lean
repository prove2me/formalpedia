-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.ELL.finite_range_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:31:34.831229+00:00
-- url     : https://prove2.me/submissions/a265aaea-5c3f-4cef-94c8-446b186cd233

import Mathlib
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
import Definitions.hex_e1.hex_b5.Def_GroundTheory_GlobalFields_ComplexMultiplication_AutCFixed
import Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
import Theorems.hex_c5.hex_da.Thm_GroundTheory_Global_Elliptic_ELL_j_map
import Theorems.hex_45.hex_fd.Thm_GroundTheory_Global_Elliptic_finite_ell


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
theorem _root_.solution (x : ELL K) :
    (Set.range fun σ : ℂ ≃+* ℂ ↦ σ (ELL.j x)).Finite := by
  have := finite_ell hK
  refine (Set.finite_range (ELL.j (K := K))).subset ?_
  rintro _ ⟨σ, rfl⟩
  exact ⟨ELL.map σ x, ELL.j_map σ x⟩
end ELL
end GroundTheory.Global.Elliptic

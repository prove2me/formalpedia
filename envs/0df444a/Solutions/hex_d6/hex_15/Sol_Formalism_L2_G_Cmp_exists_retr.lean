-- Prove2me | solution 1 for Formalism.L2.G.Cmp.exists_retr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:57:59.191766+00:00
-- url     : https://prove2.me/submissions/e598d538-9ae2-4acb-a557-ed6f47d7ed6e

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
import Theorems.hex_26.hex_e6.Thm_Formalism_L2_G_Cmp_exists_fun_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {LL Kf : Type} [Field LL] [Field Kf] (e : LL →+* Kf)
namespace Formalism.L2.G.Cmp
theorem _root_.solution : ∃ π : Kf →+ LL, (∀ a x, π (e a * x) = a * π x) ∧ ∀ a, π (e a) = a := by
  obtain ⟨π, hπ, h1⟩ := exists_fun_ne e (one_ne_zero : (1 : Kf) ≠ 0)
  refine ⟨(AddMonoidHom.mulLeft (π 1)⁻¹).comp π, fun a x => ?_, fun a => ?_⟩
  · show (π 1)⁻¹ * π (e a * x) = a * ((π 1)⁻¹ * π x)
    rw [hπ]
    ring
  · show (π 1)⁻¹ * π (e a) = a
    have h2 := hπ a 1
    rw [mul_one] at h2
    rw [h2, mul_left_comm, inv_mul_cancel₀ h1, mul_one]
end Formalism.L2.G.Cmp

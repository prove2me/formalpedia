-- Prove2me | solution 1 for Formalism.L2.Theta.resEta_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:34:21.180416+00:00
-- url     : https://prove2.me/submissions/78635b8a-e0dc-45e6-931e-47e2d0f8d52f

import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Theorems.hex_38.hex_41.Thm_Formalism_L2_Theta_eta_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {χ χ' : (AE D)ˣ →* Circle} {n m : ℕ}
namespace Formalism.L2.Theta
theorem _root_.solution (h : ResEta D χ n) : ResEta D χ⁻¹ n := by
  refine ⟨h.1, fun η hη b => ?_⟩
  rw [MonoidHom.inv_apply, h.2 η hη b, ← inv_pow]
  congr 1
  have h2 := eta_sq hη b
  exact inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h2)
end Formalism.L2.Theta

-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.integral_holo_mul_db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:26:45.889135+00:00
-- url     : https://prove2.me/submissions/d001fef6-d2fb-47f3-bf65-5f05a9dddd96

import Definitions.hex_2e.hex_87.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedSt
import Definitions.hex_c3.hex_7b.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ExistsLintegralCompactLe
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_6e.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_db_eq_zero
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck
import Theorems.hex_9d.hex_f2.Thm_ReciprocityTheory_L2DbarEstimates_integral_db_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.F
theorem _root_.solution (n : ℕ) {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (z : M → V n)
    (hz : IsLocalHomeomorph z) (F : M → ℂ) (hF : Holo n z F) (φ : M → ℂ) (hφ : IsTest n z φ)
    (j : Fin n) : ∫ x, F x * db n z j φ x ∂vol n z = 0 := by
  have h := integral_db_mul n z hz j F φ (Smooth.ck n z 1 F (Holo.smooth n z F hF))
    (Smooth.ck n z 1 φ hφ.1) hφ.2
  have h0 : (fun x => db n z j F x * φ x) = fun _ => 0 :=
    funext fun x => by simp [Holo.db_eq_zero n z F hF j x]
  rw [h0, integral_zero] at h
  exact neg_eq_zero.mp h.symm
end ReciprocityTheory.L2DbarEstimates.F

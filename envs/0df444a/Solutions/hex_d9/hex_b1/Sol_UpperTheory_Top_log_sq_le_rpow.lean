-- Prove2me | solution 1 for UpperTheory.Top.log_sq_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:41:10.363041+00:00
-- url     : https://prove2.me/submissions/ece3f94b-2024-4e47-9c2d-b2d74a2e6868

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_80.hex_ef.Def_Development_AutomorphicArithmetic_CharacterBoxes_ExistsPageN
import Definitions.hex_c7.hex_27.Def_Development_AutomorphicArithmetic_CharacterBoxes_DivinNOfHypV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions
namespace UpperTheory.Top
theorem _root_.solution {eps : ℝ} (h : 0 < eps) :
    ∃ x0 : ℝ, ∀ x ≥ x0, Real.log x ^ 2 ≤ x ^ eps := by
  have h1 := (isLittleO_log_rpow_atTop (half_pos h)).bound one_pos
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 h1
  refine ⟨max x0 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have h2 := hx0 x (le_trans (le_max_left _ _) hx)
  have hp : 0 ≤ x ^ (eps / 2) := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1), abs_of_nonneg hp,
    one_mul] at h2
  have h3 : x ^ eps = (x ^ (eps / 2)) ^ 2 := by
    rw [sq, ← Real.rpow_add (by linarith)]
    congr 1
    ring
  rw [h3]
  exact pow_le_pow_left₀ (Real.log_nonneg hx1) h2 2
end UpperTheory.Top

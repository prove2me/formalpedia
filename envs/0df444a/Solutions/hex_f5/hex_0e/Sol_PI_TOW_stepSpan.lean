-- Prove2me | solution 1 for PI.TOW.stepSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T10:40:11.273615+00:00
-- url     : https://prove2.me/submissions/304a10f4-b756-41b6-b55d-d40f8404c613

import Mathlib
import Definitions.hex_51.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_FockLin
import Definitions.hex_f0.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_OkSmulRight
import Theorems.hex_c1.hex_cf.Thm_PI_TOW_ok_zero_left
import Theorems.hex_17.hex_f8.Thm_PI_TOW_ok_zero_right
import Theorems.hex_10.hex_58.Thm_PI_TOW_ok_add_left
import Theorems.hex_17.hex_b0.Thm_PI_TOW_ok_add_right
import Theorems.hex_ca.hex_6f.Thm_PI_TOW_ok_smul_left
import Theorems.hex_1d.hex_cf.Thm_PI_TOW_ok_smul_right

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
open PI PI.TOW
open PI.TO
variable {K : Type} [Field K] {n' m : ℕ} {vec : Fin n' → Bool} {TT : Finset (Fin n')} {d : Fin n' → ℕ} {c : ℕ}
namespace PI.TOW
theorem _root_.solution : StepSpan := by
  intro K _ n' m vec TT d c M hM β hβ s hs
  unfold PI.TO.tensorLat at hβ hs
  have key : ∀ F : Fin n' → MvPolynomial (Fin (m + 1) × Fin (m + 1)) K, (∀ t, F t ∈ M t) →
      Ok K n' m vec TT d c (∏ t, PI.TO.blockEmb K t (F t)) s := by
    intro F hF
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨S, hS, rfl⟩ := hx
      exact hM F S hF hS
    | zero => exact ok_zero_right _
    | add x y _ _ hx hy => exact ok_add_right hx hy
    | smul a x _ hx => exact ok_smul_right a hx
  induction hβ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, hF, rfl⟩ := hx
    exact key F hF
  | zero => exact ok_zero_left _
  | add x y _ _ hx hy => exact ok_add_left hx hy
  | smul a x _ hx => exact ok_smul_left a hx
end PI.TOW

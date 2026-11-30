-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc1.isCutFn_iteratedDeriv_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:31:55.437794+00:00
-- url     : https://prove2.me/submissions/3232c450-2969-44cb-b5b4-5ae9ef8ed1e3

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_b0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCutFnIteratedDerivScale
import Theorems.hex_ce.hex_c7.Thm_GlobalTheory_PsCo_Pc1_iteratedDeriv_scale_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc1
namespace GlobalTheory.PsCo.Pc1
theorem _root_.solution {G : ℝ → ℝ} (hGs : ContDiff ℝ ∞ G) (hG : ∀ x, 1 ≤ x → G x = 0) {t : ℝ}
    (ht : 0 < t) (k : ℕ) : IsCutFn (iteratedDeriv k (fun y => G (t * y))) := by
  refine ⟨?_, 2 / t, fun x hx => iteratedDeriv_scale_eq_zero hG ht k ?_⟩
  · rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv k (hGs.comp (contDiff_const.mul contDiff_id))
  · have : 2 ≤ t * x := by rwa [div_le_iff₀ ht, mul_comm] at hx
    linarith
end GlobalTheory.PsCo.Pc1

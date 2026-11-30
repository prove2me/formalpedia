-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc1.iteratedDeriv_scale_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:18:48.536993+00:00
-- url     : https://prove2.me/submissions/3b747b99-ff51-4410-b204-fd24dccd140a

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_b0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCutFnIteratedDerivScale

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
theorem _root_.solution {G : ℝ → ℝ} (hG : ∀ x, 1 ≤ x → G x = 0) {t : ℝ} (ht : 0 < t) (k : ℕ)
    {x : ℝ} (hx : 1 < t * x) : iteratedDeriv k (fun y => G (t * y)) x = 0 := by
  have hev : (fun y => G (t * y)) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    have hopen : IsOpen {y : ℝ | 1 < t * y} := isOpen_lt continuous_const (continuous_const.mul continuous_id)
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hG _ (le_of_lt hy)
  rw [hev.iteratedDeriv_eq k]
  simp [iteratedDeriv_const]
end GlobalTheory.PsCo.Pc1

-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.dT_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:02:23.404336+00:00
-- url     : https://prove2.me/submissions/d3f1d8b1-a59d-4be3-8129-0f24977f4379

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) {k : ℕ} (a : 𝔼) (v : Fin k → 𝔼) :
    dT (Fin.cons a v) f = fun x ↦ fderiv ℝ (dT v f) x a := by
  funext x
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
    (hf.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast WithTop.coe_lt_top _)) x
  rw [dT, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
  exact (fderiv_continuousMultilinear_apply_const_apply hd v a).symm
end GroundTheory.Automorphic.Sobolev

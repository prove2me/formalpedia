-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.hsD_pderiv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:03:14.784836+00:00
-- url     : https://prove2.me/submissions/384f88bd-942e-46fe-9340-0cb37953368e

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Theorems.hex_ec.hex_09.Thm_GroundTheory_Automorphic_Sobolev_hsD_add_sq
import Theorems.hex_9f.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_hsD_nonneg
import Theorems.hex_d9.hex_0c.Thm_GroundTheory_Automorphic_Sobolev_hsD_sq
import Theorems.hex_9d.hex_b4.Thm_GroundTheory_Automorphic_Sobolev_norm_iteratedFDeriv_le_hsD
import Theorems.hex_86.hex_96.Thm_GroundTheory_Automorphic_Sobolev_norm_pderiv_le
import Theorems.hex_f6.hex_70.Thm_GroundTheory_Automorphic_Sobolev_pdT_pderiv_comm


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
open Finset
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) (α : Fin n → ℕ) (j : ℕ) (x : 𝔼) :
    hsD j (pderiv α f) x ≤ hsD (mabs α + j) f x := by
  refine (pow_le_pow_iff_left₀ (hsD_nonneg _ _ _) (hsD_nonneg _ _ _) two_ne_zero).1 ?_
  rw [hsD_sq, hsD_add_sq hf]
  refine sum_le_sum fun J _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [pdT_pderiv_comm hf]
  exact (norm_pderiv_le _ α x).trans (norm_iteratedFDeriv_le_hsD _ _ x)
end GroundTheory.Automorphic.Sobolev

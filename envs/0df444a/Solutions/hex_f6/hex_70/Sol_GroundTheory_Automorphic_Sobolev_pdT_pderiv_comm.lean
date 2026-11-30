-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.pdT_pderiv_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:01:30.436115+00:00
-- url     : https://prove2.me/submissions/08341e0c-ec15-44a9-9def-7670f26ccb80

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_44.hex_ec.Thm_P2M_GroundTheory_Automorphic_Sobolev_pderiv_eq_dT__413d33f6585e
import Theorems.hex_a9.hex_a6.Thm_GroundTheory_Automorphic_Sobolev_dT_comm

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
theorem _root_.solution {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) {k : ℕ} (I : Fin k → Fin n)
    (α : Fin n → ℕ) : pdT I (pderiv α f) = pderiv α (pdT I f) := by
  rw [pderiv_eq_dT', pderiv_eq_dT', pdT, pdT, dT_comm hf]
end GroundTheory.Automorphic.Sobolev

-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.contDiff_dList
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:44:55.174576+00:00
-- url     : https://prove2.me/submissions/b83fcc2b-f7c6-4552-b707-941477e41f02

import Mathlib
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Theorems.hex_6f.hex_8b.Thm_GroundTheory_Automorphic_Sobolev_contDiff_fderiv_apply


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
theorem _root_.solution {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) : ∀ L : List 𝔼, ContDiff ℝ ∞ (dList L f)
  | [] => hf
  | a :: L => contDiff_fderiv_apply (solution hf L) a
end GroundTheory.Automorphic.Sobolev

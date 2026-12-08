-- Prove2me | solution 2 for GroundTheory.Automorphic.Sobolev.pderiv_eq_dT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:54:10.143624+00:00
-- url     : https://prove2.me/submissions/c84e2caf-1d2e-4b0d-beb5-ff60c5842393

import Mathlib
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff
noncomputable section
variable {n : ℕ}
theorem solution (α : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : pderiv α f x = dT (mdir α) f x := by 
  first | rfl | exact Iff.rfl | (ext; rfl)

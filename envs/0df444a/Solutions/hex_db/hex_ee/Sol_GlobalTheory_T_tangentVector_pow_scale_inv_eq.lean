-- Prove2me | solution 1 for GlobalTheory.T.tangentVector_pow_scale_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:09:19.829999+00:00
-- url     : https://prove2.me/submissions/4411a8bf-65c7-4364-a8a5-213ac477b2c0

import Mathlib
import Definitions.hex_86.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorPowScaleInvEq
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_2c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorPowScaleInvEqStatement
import Theorems.hex_1e.hex_c8.Thm_GlobalTheory_AbelianLetters_scale_tangent_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P : Out.PolAV (Sp ℂ)) (v : epsR ℂ ⟶ P.A) (n : ℕ), 0 < n → IsTangent v → spMap (epsScaleR ((n : ℂ)⁻¹)) ≫ (v ^ n).left = v.left := by
  first | exact @GlobalTheory.AbelianLetters.scale_tangent_pow | exact GlobalTheory.AbelianLetters.scale_tangent_pow | (intros; apply GlobalTheory.AbelianLetters.scale_tangent_pow <;> assumption)
end _root_.GlobalTheory.T

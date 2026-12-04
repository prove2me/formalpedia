-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.derivWeierstrassP_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:31:34.788009+00:00
-- url     : https://prove2.me/submissions/5fda90e6-ed9a-4fac-a5d5-bf37485f8e13

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_d4.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticConstant
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {c : ℂ}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (hc : c ≠ 0) (h : (L'.lattice : Set ℂ) = (c * ·) '' L.lattice)
    (z : ℂ) : ℘'[L'] (c * z) = (c ^ 3)⁻¹ * ℘'[L] z := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP, ← (latticeScaleEquiv hc h).tsum_eq,
    mul_neg, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun l ↦ ?_
  show 2 / (c * z - c * (l : ℂ)) ^ 3 = (c ^ 3)⁻¹ * (2 / (z - l) ^ 3)
  rw [← mul_sub, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring
end GroundTheory.Global.Elliptic

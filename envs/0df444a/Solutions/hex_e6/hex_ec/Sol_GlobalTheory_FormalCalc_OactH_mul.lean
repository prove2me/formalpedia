-- Prove2me | solution 1 for GlobalTheory.FormalCalc.OactH_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T00:27:42.364845+00:00
-- url     : https://prove2.me/submissions/f8bca669-f157-4f9f-a7d0-497203fe2f03

import Mathlib
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_90.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CoeffSingleLawAdd
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BetaHSumSmulRight
import Theorems.hex_ab.hex_24.Thm_GlobalTheory_FormalCalc_dAct_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.FormalCalc
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
  (k : Type) [CommRing k] [Algebra R k]
namespace GlobalTheory.FormalCalc
theorem _root_.solution (B : FB R d O) (a b : O) (ξ : (Fin d → k) × (Fin d → k)) :
    OactH k B (a * b) ξ = OactH k B a (OactH k B b ξ) := by
  simp only [OactH, star_mul, dAct_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec]
end GlobalTheory.FormalCalc

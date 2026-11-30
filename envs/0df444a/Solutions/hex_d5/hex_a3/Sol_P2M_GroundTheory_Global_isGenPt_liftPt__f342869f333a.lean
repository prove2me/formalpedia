-- Prove2me | solution 1 for P2M_GroundTheory_Global_isGenPt_liftPt__f342869f333a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:04:17.307048+00:00
-- url     : https://prove2.me/submissions/b06682c5-3772-4d41-bb50-d556e13b0402

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
import Theorems.hex_f0.hex_2c.Thm_GroundTheory_Arith_Abelian_transcendental_genX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable [DecidableEq (ResidueField (gaussRing (gaussCurve W W)))]
variable [W.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution : IsGenPt (W.baseChange K) (liftPt₁ K W) :=
  isGenPt_map _ _ (transcendental_genX _)
end GroundTheory.Global

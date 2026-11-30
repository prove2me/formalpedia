-- Prove2me | solution 1 for GlobalTheory.HermNbr.hf_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:20.230599+00:00
-- url     : https://prove2.me/submissions/fe395afe-8fec-4e3c-9dce-2bc7e4c8680b

import Mathlib
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Definitions.hex_ff.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdPowMemOfLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
namespace GlobalTheory.HermNbr
theorem _root_.solution (cK : K ≃+* K) (J g : Matrix (Fin r) (Fin r) K)
    (hU : (g.map cK).transpose * J * g = J) (x y : Fin r → K) :
    hf cK J (g.mulVec x) (g.mulVec y) = hf cK J x y := by
  have e1 : (fun i => cK (g.mulVec x i)) = (g.map cK).mulVec (fun i => cK (x i)) := by
    funext i
    exact RingHom.map_mulVec cK.toRingHom g x i
  unfold hf
  rw [e1, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hU]
end GlobalTheory.HermNbr

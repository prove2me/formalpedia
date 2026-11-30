-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.gammaRed_gammaPhi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:51:43.16986+00:00
-- url     : https://prove2.me/submissions/165c6c0e-0e12-483a-bbb6-fb5fb2b9100e

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_71.hex_14.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaPhi_tmul
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable (a : ℕ) (σ : normInteger K →+* normInteger K)
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution (hσ : ∀ x, residue (normInteger K) (σ x) = residue (normInteger K) x ^ p ^ a) (x : Gamma p ι) :
    gammaRed p ι (gammaPhi p ι a σ hσ x) = gammaRed p ι x ^ p ^ a := by
  induction x using TensorProduct.induction_on with
  | zero => simp [zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  | tmul w o =>
    rw [gammaPhi_tmul p ι a σ hσ, gammaRed_tmul, gammaRed_tmul, wittOverFrob_coeff, hσ, map_pow, mul_pow]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    exact (add_pow_expChar_pow _ _ p a).symm
end GroundTheory.PAdicHodge.ExtRobba

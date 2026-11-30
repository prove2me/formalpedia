-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.q_smul_hB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:22:05.194527+00:00
-- url     : https://prove2.me/submissions/c98cd561-f503-4aa5-83a6-ec2edbb3fce1

import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Definitions.hex_c3.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_ContinuousHt
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem re_star_dotProduct_self_eq_nsq (v : Fin N → ℂ) : (star v ⬝ᵥ v).re = nsq v := by
  unfold nsq
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
end PositivityTheory.KB.HeightDistance
end
end

set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution (c : ℝ) (B : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ) (y : Lat L N) :
    q (c • hB B) y = c * tv B y := by
  show qR (c • hB B) (toR y) = c * tv B y
  unfold qR tv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  show (star (toR y w) ⬝ᵥ (c • ((B w)ᴴ * B w)) *ᵥ toR y w).re = c * nsq (B w *ᵥ toR y w)
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, re_star_dotProduct_self_eq_nsq]
end PositivityTheory.KB.HeightDistance

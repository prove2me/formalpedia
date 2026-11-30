-- Prove2me | solution 1 for OAI.PiExponent.FormalInterpolation.eventual_logarithmic_ideal_bounded_representatives
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Eyal1990
-- created : 2026-10-13T05:22:43.454567+00:00
-- url     : https://prove2.me/submissions/69952585-d987-4a18-a69d-a0a4fe611039
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_84.hex_63.Def_OAI_PiExponent_TruncatedPolynomialJets
import Theorems.hex_2d.hex_47.Thm_OAI_PiExponent_FormalInterpolation_eventual_scaled_truncated_matrix_surjective
import Theorems.hex_69.hex_79.Thm_OAI_PiExponent_FormalInterpolation_bounded_packet_representative_from_matrix_surjectivity
import Theorems.hex_a5.hex_c2.Thm_OAI_PiExponent_FormalInterpolation_equal_truncated_packets_implies_ideal_power

open OAI.PiExponent OAI.PiExponent.DeterminantContradiction OAI.PiExponent.FormalInterpolation

theorem solution
    (nu : Real) (hnu : 2 < nu) (d : FixedData nu)
    (R : Rat) (T : Fin d.m → Nat) (e : Fin (d.m + 1) → Nat)
    (hR : 0 < R) (he : ∀ i, 0 < e i)
    (hT : ∀ i, InterpolationMatrix.rowWeights d.v0 d.base.theta
      (MatrixArithmetic.logWeights (finiteDenominators d)) i.succ ≤
      (T i : Real) * InterpolationMatrix.rowWeights d.v0 d.base.theta
        (MatrixArithmetic.logWeights (finiteDenominators d)) 0)
    (hscale : ∀ i, (R : Real) = (e i : Real) *
      InterpolationMatrix.rowWeights d.v0 d.base.theta
        (MatrixArithmetic.logWeights (finiteDenominators d)) i) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ P : MvPolynomial (Fin (d.m + 1)) Complex,
      ∃ Q : WeightedPolynomial d.w0
          (MatrixArithmetic.logWeights (finiteDenominators d)) ((n : Real) * (R : Real)),
        P - Q.val ∈ (logarithmicCentersIdeal
          (fun j : Fin d.K => fun i => (j.val : Complex) *
            MatrixArithmetic.rationalCenters (finiteNumerators d) (finiteDenominators d) i)
          T e) ^ n := by
  obtain ⟨N, hN⟩ :=
    OAI.PiExponent.FormalInterpolation.eventual_scaled_truncated_matrix_surjective
      nu hnu d R T e hR he hT hscale
  refine ⟨N, ?_⟩
  intro n hn P
  have hmat := hN n hn
  obtain ⟨Q, hQ⟩ :=
    OAI.PiExponent.FormalInterpolation.bounded_packet_representative_from_matrix_surjectivity
      nu d R T e hR he hT hscale n P hmat
  refine ⟨Q, ?_⟩
  exact OAI.PiExponent.FormalInterpolation.equal_truncated_packets_implies_ideal_power
    nu d R T e hR he hT hscale n P Q.val hQ

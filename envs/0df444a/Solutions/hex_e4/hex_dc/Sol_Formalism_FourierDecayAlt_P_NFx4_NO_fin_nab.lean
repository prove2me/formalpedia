-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.fin_nab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:58:20.90263+00:00
-- url     : https://prove2.me/submissions/dd5e3add-e1ec-47d9-aafb-42f9046c94e0

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution {R : Type} [Ring R] {ι : Type} (s : Finset ι) (Ps : ι → R) (hsum : ∑ i ∈ s, Ps i = 1)
    (N Z W U : R) (hZ : Z * W = W * Z) (h : ∀ i ∈ s, ((-N - Z) * W - W * (-N - Z)) * Ps i = U * Ps i) :
    N * W = W * N - U := by
  have h2 : (-N - Z) * W - W * (-N - Z) = U := by
    calc (-N - Z) * W - W * (-N - Z) = ((-N - Z) * W - W * (-N - Z)) * ∑ i ∈ s, Ps i := by rw [hsum, mul_one]
      _ = ∑ i ∈ s, U * Ps i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl h
      _ = U := by rw [← Finset.mul_sum, hsum, mul_one]
  have h3 : W * N - N * W = U := by
    rw [← h2]
    simp only [sub_mul, mul_sub, neg_mul, mul_neg, hZ]
    abel
  rw [← h3]
  abel
end Formalism.FourierDecayAlt.P.NFx4.NO

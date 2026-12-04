-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.pair_lastVec_colShift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:40:55.356754+00:00
-- url     : https://prove2.me/submissions/d7f373e5-dffc-40bc-960c-3a54f5325ce6

import Mathlib
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open AutomorphicForm FourierWhittaker
variable {n : ℕ} {R : Type*} [CommRing R]
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {K : Type*} [Field K] [NumberField K] {k j : ℕ} (hkj : k < j)
    (x : Fin k → 𝔸[K]) (y : Fin j → 𝔸[K]) :
    pair (lastVec (K := K) j) (colShift hkj x y) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i.val + 1 = j
  · rw [colShift, dif_neg (by omega), mul_zero]
  · rw [lastVec, if_neg hi, map_zero, zero_mul]
end GroundTheory.Automorphic.MultiplicityOne

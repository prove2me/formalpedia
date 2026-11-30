-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_hasFDerivAt_coordDiv_24deb6ec107a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:05:03.105175+00:00
-- url     : https://prove2.me/submissions/af869261-b41e-4d02-8675-7f7b869e0220

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Theorems.hex_82.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_one_add_normSqSum_pos_b0879a88371d
import Theorems.hex_6f.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_hasFDerivAt_normSqSum_411d6f51b813

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (k : Fin N) (z : Fin N → ℂ) :
    HasFDerivAt (fun u : Fin N → ℂ => (1 + normSqSum u)⁻¹ • u k)
      ((1 + normSqSum z)⁻¹ • (ContinuousLinearMap.proj k : (Fin N → ℂ) →L[ℝ] ℂ) +
        ((-((1 + normSqSum z) ^ 2)⁻¹) • dNormSqSum z).smulRight (z k)) z := by
  have hinv : HasFDerivAt (fun u : Fin N → ℂ => (1 + normSqSum u)⁻¹)
      ((-((1 + normSqSum z) ^ 2)⁻¹) • dNormSqSum z) z :=
    (hasDerivAt_inv (one_add_normSqSum_pos z).ne').comp_hasFDerivAt z
      ((hasFDerivAt_normSqSum z).const_add 1)
  exact hinv.smul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k).hasFDerivAt
end GroundTheory.Heights₂.Heights

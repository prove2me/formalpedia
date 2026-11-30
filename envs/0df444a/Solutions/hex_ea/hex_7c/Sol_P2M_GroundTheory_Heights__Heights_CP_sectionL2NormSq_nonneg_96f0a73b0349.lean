-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_sectionL2NormSq_nonneg_96f0a73b0349
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:28:51.65306+00:00
-- url     : https://prove2.me/submissions/bd389e07-50af-4785-b470-ca8d9d170e5c

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy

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
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution (n : ℕ) (P : MvPolynomial (Fin (N + 1)) ℂ) : 0 ≤ sectionL2NormSq (N := N) n P :=
  integral_nonneg fun _ => sq_nonneg _
end GroundTheory.Heights₂.Heights.CP

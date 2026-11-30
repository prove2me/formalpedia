-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_sample_degrees_72960832195c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:12.125764+00:00
-- url     : https://prove2.me/submissions/ef48ca35-41eb-4159-b202-2b1206f7aa25

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_79.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SecondVolumeConstantNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial GroundTheory.Heights₂.Heights
set_option linter.dupNamespace false
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
theorem _root_.solution : (Finsupp.single ((0 : Fin 3), (0 : Fin 2)) 4).degree = antisymDegree (Fin 3) 2 + 1 ∧
    (X ((0 : Fin 3), (0 : Fin 2)) ^ 3 : MvPolynomial (Fin 3 × Fin 2) ℝ).IsHomogeneous (antisymDegree (Fin 3) 2) := by
  rw [dim_three]
  exact ⟨by simp, (isHomogeneous_X ℝ _).pow 3⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB

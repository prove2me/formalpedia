-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.isCompact_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:00:50.577947+00:00
-- url     : https://prove2.me/submissions/d99bd02d-409e-4d65-a81f-5ff586b330d5

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {E : Type} [NontriviallyNormedField E] [StarRing E]
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution (r : ℕ) [ContinuousStar E] [ProperSpace E] (B : ℝ) :
    IsCompact {h : unitaryGroup (Fin r) E | ∀ i j, ‖(h : Matrix (Fin r) (Fin r) E) i j‖ ≤ B} := by
  have hc : IsCompact {A : Matrix (Fin r) (Fin r) E | ∀ i j, ‖A i j‖ ≤ B} := by
    have h : IsCompact (Set.pi Set.univ fun _ : Fin r => Set.pi Set.univ fun _ : Fin r =>
        Metric.closedBall (0 : E) B) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have e : {A : Matrix (Fin r) (Fin r) E | ∀ i j, ‖A i j‖ ≤ B} = (Set.pi Set.univ fun _ : Fin r =>
        Set.pi Set.univ fun _ : Fin r => Metric.closedBall (0 : E) B) := by
      ext A
      exact ⟨fun H i _ j _ => mem_closedBall_zero_iff.2 (H i j),
        fun H i j => mem_closedBall_zero_iff.1 (H i trivial j trivial)⟩
    rw [e]; exact h
  exact (isClosed_unitary (R := Matrix (Fin r) (Fin r) E)).isClosedEmbedding_subtypeVal.isCompact_preimage hc
end GlobalTheory.JR.UnitChar

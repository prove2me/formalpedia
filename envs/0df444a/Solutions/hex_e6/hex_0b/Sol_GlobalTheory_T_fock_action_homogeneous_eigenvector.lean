-- Prove2me | solution 1 for GlobalTheory.T.fock_action_homogeneous_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:52:50.402775+00:00
-- url     : https://prove2.me/submissions/057eb927-9350-4c3e-bcce-b368e091625e

import Mathlib
import Definitions.hex_73.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvector
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Theorems.hex_3b.hex_de.Thm_GlobalTheory_FockScalarType_mem_span_raising


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℚ) (e e₀ : ℕ) (f g : Formalism.BasicNotions.TH.Pol P Q R S),
    f ∈ Formalism.BasicNotions.TH.homog (Formalism.BasicNotions.TH.Ln P Q R S) e →
    (∀ Y : Formalism.BasicNotions.TH.Mat P Q, Formalism.BasicNotions.TH.IsKC Y → Formalism.BasicNotions.TH.fockAct1 P Q R S Y f = ((x : ℂ) * Y.trace) • f) →
    g ≠ 0 → g ∈ Formalism.BasicNotions.TH.homog (Formalism.BasicNotions.TH.Ln P Q R S) e₀ →
    (∀ Y : Formalism.BasicNotions.TH.Mat P Q, Formalism.BasicNotions.TH.IsKC Y → Formalism.BasicNotions.TH.fockAct1 P Q R S Y g = ((x : ℂ) * Y.trace) • g) →
    e₀ < e →
    f ∈ Submodule.span ℂ {f' | ∃ Z : Formalism.BasicNotions.TH.Mat R S, Formalism.BasicNotions.TH.IsPC Z ∧
      ∃ g' ∈ Formalism.BasicNotions.TH.homog (Formalism.BasicNotions.TH.Ln P Q R S) (e - 2),
        (∀ Y : Formalism.BasicNotions.TH.Mat P Q, Formalism.BasicNotions.TH.IsKC Y → Formalism.BasicNotions.TH.fockAct1 P Q R S Y g' = ((x : ℂ) * Y.trace) • g') ∧
        f' = Formalism.BasicNotions.TH.plusPart (Formalism.BasicNotions.TH.fockAct2 P Q R S Z) g'} := by
  first | exact @GlobalTheory.FockScalarType.mem_span_raising | exact GlobalTheory.FockScalarType.mem_span_raising | (intros; apply GlobalTheory.FockScalarType.mem_span_raising <;> assumption)
end _root_.GlobalTheory.T
